-- Prove2me | solution 2 for HeisenbergDavenport.arithmetic_pairing_complement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:07:58.001261+00:00
-- url     : https://prove2.me/submissions/ee93232f-cb7e-4b8e-bf7a-6895a285f72b

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_6c.hex_0d.Thm_HeisenbergDavenport_pInt_pos

open HeisenbergDavenport

theorem solution (k : Nat) (s1 s2 : Int)
    (hsum : (s1 + s2) % pInt k = 0) (hne : (-s1) % pInt k ≠ 0) :
    ((-s1) % pInt k) + ((-s2) % pInt k) = pInt k := by
  have hp : 0 < pInt k := pInt_pos k
  have h1 : 0 ≤ (-s1) % pInt k ∧ (-s1) % pInt k < pInt k :=
    ⟨Int.emod_nonneg (-s1) (Int.ne_of_gt hp), Int.emod_lt_of_pos (-s1) hp⟩
  have h2 : 0 ≤ (-s2) % pInt k ∧ (-s2) % pInt k < pInt k :=
    ⟨Int.emod_nonneg (-s2) (Int.ne_of_gt hp), Int.emod_lt_of_pos (-s2) hp⟩
  have hmod : ((-s1) % pInt k + (-s2) % pInt k) % pInt k = 0 := by
    rw [← Int.add_emod]
    have hneg : -s1 + -s2 = -(s1 + s2) := by omega
    rw [hneg, Int.emod_eq_zero_of_dvd]
    exact Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero hsum)
  have hdvd : pInt k ∣ ((-s1) % pInt k + (-s2) % pInt k) := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_cases hle : q ≤ 0
    · have hm : pInt k * q ≤ pInt k * 0 := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hp)
      omega
    · omega
  have hq_lt2 : q < 2 := by
    by_cases hge : 2 ≤ q
    · have hm : pInt k * 2 ≤ pInt k * q := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hp)
      omega
    · omega
  have hq1 : q = 1 := by omega
  rw [hq1, Int.mul_one] at hq
  exact hq
