-- Prove2me | solution 1 for EdgeReconV2.legendre_prime_factorial_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:28:19.673342+00:00
-- url     : https://prove2.me/submissions/db6f2432-d727-41a2-b3e1-d06ab29237f1

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_ff.hex_a8.Thm_EdgeReconV2_fact_pos
import Theorems.hex_61.hex_36.Thm_EdgeReconV2_legendreSum_step
import Theorems.hex_6b.hex_71.Thm_EdgeReconV2_padicVal_dvd_self
import Theorems.hex_9d.hex_d1.Thm_EdgeReconV2_padicVal_mul

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {p : Nat} (hp : IsPrime p) (s R : Nat) (hs : R < p ^ s) :
    padicVal p hp.1 (fact R) = legendreSum p s R ∧
    p ^ (legendreSum p s R) ∣ fact R ∧
    ¬ (p ^ (legendreSum p s R + 1) ∣ fact R) := by
  have heq : padicVal p hp.1 (fact R) = legendreSum p s R := by
    induction R with
    | zero =>
      have h0 : ∀ k, legendreSum p k 0 = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => simp [legendreSum, ihk]
      have hv1 : padicVal p hp.1 1 = 0 := by
        unfold padicVal
        have hne : (1 : Nat) ≠ 0 := by omega
        have hmod : 1 % p ≠ 0 := by have := hp.1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [hne, hmod]
      rw [h0 s]; exact hv1
    | succ R ih =>
      simp only [fact]
      rw [padicVal_mul hp (R + 1) (fact R) (Nat.succ_pos R) (fact_pos R),
          ih (by omega), legendreSum_step hp s R hs, Nat.add_comm]
  have ⟨hd1, hd2⟩ := padicVal_dvd_self p hp.1 (fact R) (fact_pos R)
  rw [heq] at hd1 hd2
  exact ⟨heq, hd1, hd2⟩
