import OMAStatements.S_oeis_a394454
import Mathlib

-- Builds on @takanashi898’s proof in PR #23832.

open OMA.S_oeis_a394454 in
theorem OMA.solution : type_of% @OMA.S_oeis_a394454.main := by
  have h (p : ℕ) (hp : p.Prime) : {n : ℕ | 1 ≤ n ∧ p ∣ n.centralBinom}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    have := Nat.le_mul_of_pos_left (B + 2) hp.pos
    refine ⟨p * (B + 2) - 1, ⟨by omega, ?_⟩, by omega⟩
    refine (Nat.dvd_mul_right p (B + 2)).trans ?_
    convert Nat.succ_dvd_centralBinom (p * (B + 2) - 1) using 1
    omega
  refine ⟨h, fun B N => ?_⟩
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨n, hn, hN⟩ := (h p hp).exists_gt N
  exact ⟨n, hN, lt_of_lt_of_le hpB (Finset.single_le_sum (f := id)
    (fun _ _ => Nat.zero_le _) (hp.mem_primeFactors hn.2 n.centralBinom_pos.ne'))⟩
