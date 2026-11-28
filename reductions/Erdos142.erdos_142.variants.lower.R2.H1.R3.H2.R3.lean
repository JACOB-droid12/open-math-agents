import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3 of step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2
-- Credit: @JACOB-droid12

/-!
# Gowers U^(k-1) reduction on ZMod p at the convergent-Bertrand threshold (k >= 4)

We reduce the prime-cyclic `k`-AP-free density bound
  `|E| ≤ C * p / (log p * (log log p)^2)` (for all `k >= 4`)
directly inside `ZMod p` (without lifting to integers) to two statements:
- `H1`: for each `k >= 4`, every subset `E ⊆ ZMod p` exceeding the threshold
  `C * p / (log p * (log log p)^2)` whose balanced function `1_E - α` has large
  Gowers `U^(k-1)` cube sum contains a nontrivial `k`-term arithmetic progression;
- `H2`: the general Gowers `U^s` generalized von Neumann inequality on `ZMod p` for all `s >= 1`.

In `main`, we prove:
1. Exact telescoping expansion of `∏_{i < k} 1_E(x + i*d) - α^k` into `k` linear forms.
2. Exact trivial-progression count `|E|` when `E` is `k`-AP-free in `ZMod p`.
3. Asymptotic dominance `α^k * p^2 ≥ 2 * |E|` above the `C * p / (log p * (log log p)^2)` threshold.
4. Shift-permutation reindexing for `p > k` feeding the dominant linear form into `H2`
   to force the exact Gowers `U^(k-1)` lower bound required by `H1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3

open Finset Filter Real
open scoped Topology

/-- For every k >= 4, every subset of ZMod p above the convergent-Bertrand density threshold
whose balanced function has large Gowers U^(k-1) cube sum contains a nontrivial k-AP in ZMod p. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) < (E.card : ℝ) →
      (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- General Gowers U^s generalized von Neumann inequality on ZMod p for all s >= 1. -/
def H2 : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
    ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : Fin (s + 1) → ZMod p → ℝ),
      (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0)

lemma prod_sub_prod_eq_sum : ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
    ∑ m : Fin k, ∏ i : Fin k,
      if i < m then v i else if i = m then u i - v i else u i := by
  intro k
  induction k with
  | zero => intro u v; simp
  | succ k ih =>
    intro u v
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin k, u i.castSucc) * u (Fin.last k) -
        (∏ i : Fin k, v i.castSucc) * v (Fin.last k) =
        ((∏ i : Fin k, u i.castSucc) - (∏ i : Fin k, v i.castSucc)) * u (Fin.last k) +
        (∏ i : Fin k, v i.castSucc) * (u (Fin.last k) - v (Fin.last k)) := by ring
    rw [hsplit, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < m.castSucc) := not_lt.mpr (Fin.le_last _)
      have hlast2 : Fin.last k ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
      simp only [hlast1, hlast2, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      have hlt : ∀ i : Fin k, i.castSucc < Fin.last k := fun i => Fin.castSucc_lt_last i
      simp only [lt_irrefl, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [hlt i]

lemma indicator_ap_sum_eq_card {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ E then (1 : ℝ) else 0)) = (E.card : ℝ) := by
  have hinner : ∀ x : ZMod p,
      (∑ d : ZMod p, ∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ E then (1 : ℝ) else 0)) =
        if x ∈ E then (1 : ℝ) else 0 := by
    intro x
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · by_cases hx : x ∈ E
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp [hx])
    · intro d _ hd
      have hnotall : ¬ ∀ i : ℕ, i < k → x + (i : ZMod p) * d ∈ E := fun hall =>
        hfree ⟨x, d, hd, hall⟩
      push_neg at hnotall
      obtain ⟨i, hi, hni⟩ := hnotall
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin k)) (by simp [hni])
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  simp_rw [hinner]
  simp

lemma const_ap_sum_eq {p k : ℕ} [Fact p.Prime] (α : ℝ) :
    (∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α) = (p : ℝ) ^ 2 * α ^ k := by
  simp [ZMod.card, sq, mul_assoc]

lemma exists_abs_ge_of_sum_le {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (B : ℝ)
    (hB : B ≤ ∑ m : Fin k, |a m|) :
    ∃ m : Fin k, B / (k : ℝ) ≤ |a m| := by
  by_contra hall
  push_neg at hall
  have hsum : ∑ m : Fin k, |a m| < ∑ _m : Fin k, (B / (k : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun m _ => hall m)
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [mul_div_cancel₀ _ hkpos] at hsum
  linarith

lemma eventually_threshold_dom (k : ℕ) (hk : 4 ≤ k) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ p : ℕ in Filter.atTop,
      k < p ∧ 16 ≤ p ∧
      2 * (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) ^ (k - 1) ≤
        C ^ (k - 1) * (p : ℝ) := by
  have htend : Filter.Tendsto
      (fun x : ℝ => (Real.log x) ^ (3 * (k - 1)) / x) Filter.atTop (nhds 0) := by
    have hpos3k : (0 : ℝ) < (1 : ℝ) / ((3 * (k - 1) : ℕ) : ℝ) :=
      one_div_pos.mpr (by exact_mod_cast (show 0 < 3 * (k - 1) by omega))
    have h1 := isLittleO_log_rpow_atTop hpos3k
    have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / (3 * (k - 1) : ℕ)))
        Filter.atTop (nhds 0) := h1.tendsto_div_nhds_zero
    have hpow := hlim.pow (3 * (k - 1))
    rw [zero_pow (by omega)] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le]
    have hne : ((3 * (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have hcomp : Filter.Tendsto
      (fun p : ℕ => (Real.log (p : ℝ)) ^ (3 * (k - 1)) / (p : ℝ)) Filter.atTop (nhds 0) :=
    htend.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ p : ℕ in Filter.atTop,
      (Real.log (p : ℝ)) ^ (3 * (k - 1)) / (p : ℝ) < C ^ (k - 1) / 2 :=
    (hcomp.eventually (gt_mem_nhds (by positivity)))
  filter_upwards [hbound, Filter.eventually_gt_atTop k, Filter.eventually_ge_atTop 16] with p hp hkp hp16
  refine ⟨hkp, hp16, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have h16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
    have he : Real.exp 1 ≤ (p : ℝ) := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) h16
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge_one
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg hlog_ge_one
  have hloglog_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hprod_le : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 ≤ (Real.log (p : ℝ)) ^ 3 := by
    have hsq : Real.log (Real.log (p : ℝ)) ^ 2 ≤ Real.log (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ hloglog_nonneg hloglog_le 2
    nlinarith
  have hpow_le : (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) ^ (k - 1) ≤
      (Real.log (p : ℝ)) ^ (3 * (k - 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hprod_le (k - 1)
  have hmul : (Real.log (p : ℝ)) ^ (3 * (k - 1)) ≤ C ^ (k - 1) / 2 * (p : ℝ) :=
    (div_lt_iff₀ hp_pos).mp hp |>.le
  linarith

lemma pow_two_even_abs (s : ℕ) (hs : 1 ≤ s) (x : ℝ) :
    |x| ^ (2 ^ s) = x ^ (2 ^ s) := by
  have heven : Even (2 ^ s) := Even.pow_of_ne_zero even_two (by omega)
  exact heven.pow_abs x

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3.H2 := by
  intro hinv hvn k hk
  obtain ⟨C, hC, hEv⟩ := hinv k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv, eventually_threshold_dom k hk C hC] with p hEvp ⟨hkp, hp16, hdom⟩ hp E hfree
  letI : Fact p.Prime := ⟨hp⟩
  by_contra hbig
  push_neg at hbig
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have h16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
    have he : Real.exp 1 ≤ (p : ℝ) := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) h16
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_gt_e : Real.exp 1 < Real.log (p : ℝ) := by
    have h16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
    have he3 : Real.exp (Real.exp 1) < (16 : ℝ) := by
      have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp (Real.exp 1) < Real.exp (2.72 : ℝ) := Real.exp_lt_exp.mpr h1
      have h3 : Real.exp (2.72 : ℝ) ≤ Real.exp 2.75 := Real.exp_le_exp.mpr (by norm_num)
      have h4 : Real.exp (2.75 : ℝ) < (16 : ℝ) := by
        have hsq : Real.exp (2.75 : ℝ) ^ 4 = Real.exp 11 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h11 : Real.exp 11 < (16 : ℝ) ^ 4 := by
          have he2 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hpow11 : Real.exp 1 ^ 11 < (2.72 : ℝ) ^ 11 := pow_lt_pow_left₀ he2 (Real.exp_pos 1).le (by norm_num)
          rw [← Real.exp_nat_mul] at hpow11
          norm_num at hpow11 ⊢
          linarith
        by_contra h
        push_neg at h
        have hpow4 : (16 : ℝ) ^ 4 ≤ Real.exp (2.75 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
        linarith
      linarith
    have hlt : Real.exp (Real.exp 1) < (p : ℝ) := lt_of_lt_of_le he3 h16
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
  have hloglog_pos : 0 < Real.log (Real.log (p : ℝ)) := by
    have h1 : (1 : ℝ) < Real.log (p : ℝ) := lt_trans (by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]) hlog_gt_e
    exact Real.log_pos h1
  have hdenom_pos : 0 < Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 := by positivity
  set α : ℝ := (E.card : ℝ) / (p : ℝ) with hα_def
  set f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α with hf_def
  have hα_pos : 0 < α := by
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := lt_trans (by positivity) hbig
    exact div_pos hE_pos hp_pos
  have hα_le_one : α ≤ 1 := by
    rw [hα_def, div_le_one hp_pos]
    have hcard : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at hcard
    exact_mod_cast hcard
  have hα_lb : C / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) < α := by
    rw [hα_def, lt_div_iff₀ hp_pos]
    calc C / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) * (p : ℝ)
        = C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) := by ring
      _ < (E.card : ℝ) := hbig
  have hdom_alpha : 2 ≤ α ^ (k - 1) * (p : ℝ) := by
    have hpow_lb : (C / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2)) ^ (k - 1) ≤ α ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hα_lb.le (k - 1)
    rw [div_pow] at hpow_lb
    have h1 : 2 ≤ C ^ (k - 1) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) ^ (k - 1) * (p : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact hdom
    have h2 : C ^ (k - 1) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) ^ (k - 1) * (p : ℝ) ≤
        α ^ (k - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_lb hp_pos.le
    linarith
  have hmain_lb : (p : ℝ) ^ 2 * α ^ k / 2 ≤ (p : ℝ) ^ 2 * α ^ k - (E.card : ℝ) := by
    have hE_eq : (E.card : ℝ) = α * (p : ℝ) := by
      rw [hα_def, div_mul_cancel₀ _ hp_pos.ne']
    have hk1 : k = (k - 1) + 1 := by omega
    have hmul : 2 * (α * (p : ℝ)) ≤ (α ^ (k - 1) * (p : ℝ)) * (α * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hdom_alpha (mul_pos hα_pos hp_pos).le
    have hrhs : (α ^ (k - 1) * (p : ℝ)) * (α * (p : ℝ)) = (p : ℝ) ^ 2 * α ^ k := by
      conv_rhs => rw [hk1, pow_succ]
      ring
    rw [hE_eq]
    linarith
  -- Telescoping expansion
  let u : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let T : Fin k → ℝ := fun m =>
    ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k,
      if i < m then α else if i = m then f (x + (i.val : ZMod p) * d) else u (x + (i.val : ZMod p) * d)
  have htele : (E.card : ℝ) - (p : ℝ) ^ 2 * α ^ k = ∑ m : Fin k, T m := by
    rw [← indicator_ap_sum_eq_card (by omega) E hfree, ← const_ap_sum_eq (p := p) (k := k) α]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x d : ZMod p,
        (∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ E then (1 : ℝ) else 0)) - (∏ _i : Fin k, α) =
        ∑ m : Fin k, ∏ i : Fin k,
          if i < m then α else if i = m then f (x + (i.val : ZMod p) * d) else u (x + (i.val : ZMod p) * d) := by
      intro x d
      exact prod_sub_prod_eq_sum k (fun i => u (x + (i.val : ZMod p) * d)) (fun _ => α)
    simp_rw [hpt]
    calc (∑ x : ZMod p, ∑ d : ZMod p, ∑ m : Fin k, ∏ i : Fin k,
            if i < m then α else if i = m then f (x + (i.val : ZMod p) * d) else u (x + (i.val : ZMod p) * d))
        = ∑ x : ZMod p, ∑ m : Fin k, ∑ d : ZMod p, ∏ i : Fin k,
            if i < m then α else if i = m then f (x + (i.val : ZMod p) * d) else u (x + (i.val : ZMod p) * d) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ m : Fin k, T m := Finset.sum_comm
  have hsum_abs : (p : ℝ) ^ 2 * α ^ k / 2 ≤ ∑ m : Fin k, |T m| := by
    have h1 : (p : ℝ) ^ 2 * α ^ k / 2 ≤ |∑ m : Fin k, T m| := by
      rw [← htele, abs_sub_comm]
      exact hmain_lb.trans (le_abs_self _)
    exact h1.trans (Finset.abs_sum_le_sum_abs _ _)
  obtain ⟨m, hm⟩ := exists_abs_ge_of_sum_le (by omega) T _ hsum_abs
  -- Reindex Fin ((k - 1) + 1) ≃ Fin k sending Fin.last (k - 1) to m
  set s : ℕ := k - 1 with hs_def
  have hsk : s + 1 = k := by omega
  let e0 : Fin (s + 1) ≃ Fin k := finCongr hsk
  let e : Fin (s + 1) ≃ Fin k := e0.trans (Equiv.swap (e0 (Fin.last s)) m)
  have he_last : e (Fin.last s) = m := by simp [e]
  let c : Fin (s + 1) → ZMod p := fun i => ((e i).val : ZMod p)
  have hc_inj : Function.Injective c := by
    intro i j hij
    have hval : (e i).val = (e j).val := by
      have hi : (e i).val < p := lt_trans (e i).isLt hkp
      have hj : (e j).val < p := lt_trans (e j).isLt hkp
      have h1 : ((e i).val : ZMod p).val = ((e j).val : ZMod p).val := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h1
    exact e.injective (Fin.ext hval)
  let g : Fin (s + 1) → ZMod p → ℝ := fun i x =>
    if e i < m then α else if e i = m then f x else u x
  have hg_last : g (Fin.last s) = f := by
    ext x
    simp [g, he_last]
  have hg_bdd : ∀ i : Fin s, ∀ x : ZMod p, |g i.castSucc x| ≤ 1 := by
    intro i x
    have hne : e i.castSucc ≠ m := by
      rw [← he_last]
      exact fun h => (Fin.castSucc_lt_last i).ne (e.injective h)
    dsimp [g]
    simp only [hne, ↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg hα_pos.le]; exact hα_le_one
    · dsimp [u]; split_ifs <;> norm_num
  have hTm_eq : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), g i (x + c i * d)) = T m := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro d _
    exact Equiv.prod_comp e (fun j =>
      if j < m then α else if j = m then f (x + (j.val : ZMod p) * d) else u (x + (j.val : ZMod p) * d))
  have hvn_app := hvn s p (by omega) c hc_inj g hg_bdd
  rw [hTm_eq, hg_last] at hvn_app
  have hTm_lb : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) ≤ (T m) ^ (2 ^ s) := by
    rw [← pow_two_even_abs s (by omega) (T m)]
    have hfrac : (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) = ((p : ℝ) ^ 2 * α ^ k / 2) / (k : ℝ) := by ring
    rw [hfrac]
    exact pow_le_pow_left₀ (by positivity) hm (2 ^ s)
  have hcomb := hTm_lb.trans hvn_app
  have hcube : (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) ≤
      ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
        ∏ ω : Fin s → Bool,
          f (x + ∑ j : Fin s, if ω j then h j else 0) := by
    have hexp : 2 ^ (s + 1) - s - 1 + k = 2 * 2 ^ s := by
      have hge : s + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self (n := s + 1)).le
      rw [pow_succ] at hge ⊢
      omega
    have hsplit_lhs : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) =
        (p : ℝ) ^ (2 ^ (s + 1) - s - 1) * ((p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)) := by
      have h1 : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) =
          ((p : ℝ) ^ 2) ^ (2 ^ s) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) := by
        rw [mul_div_assoc, mul_pow]
      rw [h1, ← pow_mul, ← mul_assoc, ← pow_add, hexp]
    rw [hsplit_lhs] at hcomb
    exact le_of_mul_le_mul_left hcomb (pow_pos hp_pos _)
  exact hfree (hEvp E hbig hcube)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3
