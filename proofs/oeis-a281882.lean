import OMAStatements.S_oeis_a281882
import Mathlib

-- Greathouse's OEIS proof, building on PRs 54425 and 97065.

open OMA.S_oeis_a281882

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := by
  intro p hp
  unfold IsTerm
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
  refine ⟨?_, by rintro (rfl | rfl) <;> decide⟩
  intro h
  by_cases h2 : p = 2
  · exact Or.inl h2
  right
  obtain ⟨e, o, ho, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show p + 1 ≠ 0 by omega)
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hm
    rw [← hm] at ho
    exact (Nat.not_even_iff_odd.mpr ho) (hp.odd_of_ne_two h2).add_one
  have hc : Nat.Coprime (2 ^ e) o := (Nat.coprime_two_left.mpr ho).pow_left e
  rw [hm, Nat.Coprime.card_divisors_mul hc, Nat.divisors_prime_pow Nat.prime_two,
    Finset.card_map, Finset.card_range] at h
  have ho1 : o.divisors.card = 1 := by
    rcases Nat.prime_mul_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  rw [(Nat.divisors_card_eq_one_iff o).mp ho1, mul_one] at hm
  rw [ho1, mul_one] at h
  have he1 : e ≠ 1 := by
    rintro rfl
    norm_num at hm
    exact hp.ne_one (by omega)
  have hp' : (2 ^ e - 1).Prime := by rwa [show 2 ^ e - 1 = p by omega]
  have hep := (Nat.prime_of_pow_sub_one_prime he1 hp').2
  have he2 : e = 2 := by
    rcases hep.eq_two_or_odd' with he2 | ⟨a, ha⟩
    · exact he2
    rcases h.eq_two_or_odd' with he2 | ⟨b, hb⟩ <;> omega
  subst e
  norm_num at hm
  omega
