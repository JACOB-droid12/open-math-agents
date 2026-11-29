import OMAStatements.S_oeis_a158470

-- Builds on the original proof by @ceejcake and the shortening in PR #66090.
-- A single finite check supplies the square residues modulo 3 and 5.
open OMA.S_oeis_a158470

private theorem mod_nonzero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p % q ≠ 0 := fun h =>
  hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (Nat.dvd_of_mod_eq_zero h)).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a158470.main := by
  intro k hk ⟨s, square⟩ gap
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  simp only [prime, show i + 2 - 1 = i + 1 by omega,
    Nat.add_sub_cancel] at square gap ⊢
  set a := Nat.nth Nat.Prime i
  set b := Nat.nth Nat.Prime (i + 1)
  set c := Nat.nth Nat.Prime (i + 2)
  have ha : a.Prime := Nat.prime_nth_prime i
  have hb : b.Prime := Nat.prime_nth_prime (i + 1)
  have hc : c.Prime := Nat.prime_nth_prime (i + 2)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ab : a < b := mono (by omega)
  have bc : b < c := mono (by omega)
  have c8 : c = a + 8 := by omega
  have a2 := ha.two_le
  have bOdd := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have cOdd := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have noTen : s ^ 2 ≠ 10 := fun he =>
    (by norm_num : ¬ IsSquare (10 : ℕ)) ⟨s, by rw [← pow_two, he]⟩
  have aBig : 3 < a := by omega
  have awaySix : b ≠ a + 6 := by
    intro h
    have root : 3 ≤ s := by
      by_contra! small
      have := Nat.pow_le_pow_left (show s ≤ 2 by omega) 2
      omega
    rw [show b = (s + 1) * (s - 1) by rw [← Nat.sq_sub_sq]; omega, Nat.prime_mul_iff] at hb
    omega
  have am := mod_nonzero ha Nat.prime_three (by omega)
  have bm := mod_nonzero hb Nat.prime_three (by omega)
  have bm' := mod_nonzero hb Nat.prime_five (by omega)
  have cm := mod_nonzero hc Nat.prime_five (by omega)
  have residues : ∀ t : Fin 15, let r := t.val ^ 2 % 15
      r % 3 ≠ 1 → r % 3 = 0 ∧ (r % 5 ≠ 0 → r % 5 ≠ 4 → r % 5 = 1) := by decide
  have res := residues ⟨s % 15, Nat.mod_lt s (by decide)⟩
  dsimp only at res
  simp only [← Nat.pow_mod s 2 15, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)] at res
  obtain ⟨h3, h5⟩ := res (by omega)
  have awayFour : b ≠ a + 4 := by intro h; omega
  have b2 : b = a + 2 := by omega
  have hs := h5 (by omega) (by omega)
  omega
