-- Prove2me | solution 1 for TwistedTorusOddEven.thm2_chebA_coprime_q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:15:02.624437+00:00
-- url     : https://prove2.me/submissions/bbf3bb0e-85c9-4fa2-83ea-6ad15430ae1f

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN
import Theorems.hex_f0.hex_df.Thm_TwistedTorusOddEven_thm2_pow2_chebSeq_mod_q

open TwistedTorusOddEven

theorem solution (p d : Int) (s : Nat)
    (hq : d ∣ (2 * p + 1)) (ha : d ∣ chebA p s) : d ∣ 1 := by
  have hbase : (2 * p + 1) ∣ (2 * (3 * p + 2) - 1) := ⟨3, by omega⟩
  have h1 : d ∣ ((2 : Int) ^ s * chebA p s - 1) :=
    Int.dvd_trans hq (thm2_pow2_chebSeq_mod_q p (3 * p + 2) hbase s)
  have h2 : d ∣ ((2 : Int) ^ s * chebA p s) := Int.dvd_mul_of_dvd_right ha
  have h3 : d ∣ (((2 : Int) ^ s * chebA p s) - ((2 : Int) ^ s * chebA p s - 1)) :=
    Int.dvd_sub h2 h1
  have h4 : ((2 : Int) ^ s * chebA p s) - ((2 : Int) ^ s * chebA p s - 1) = 1 := by omega
  rw [h4] at h3
  exact h3
