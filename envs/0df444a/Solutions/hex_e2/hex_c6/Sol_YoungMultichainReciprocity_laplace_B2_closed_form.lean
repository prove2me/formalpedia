-- Prove2me | solution 1 for YoungMultichainReciprocity.laplace_B2_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:47:04.82118+00:00
-- url     : https://prove2.me/submissions/9a9684d9-40f0-4525-87ba-50ae8c9110d9

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_7a.hex_72.Thm_YoungMultichainReciprocity_halfBinomSum_eq_pow4
import Theorems.hex_38.hex_d6.Thm_YoungMultichainReciprocity_halfBinomSum_eq_shiftSum

open YoungMultichainReciprocity

theorem solution (m : Nat) (hm : 1 ≤ m) :
    4 * halfBinomSum m + choose (2 * m) m = halfBinomSum (m + 1) + choose (2 * m) m ∧
    (halfBinomSum (m + 1) - choose (2 * m) m) + choose (2 * m) m = 4 * halfBinomSum m := by
  have h1 := halfBinomSum_eq_pow4 m hm
  have h2 := halfBinomSum_eq_pow4 (m + 1) (by omega)
  have hpow : 4 ^ (m + 1 - 1) = 4 * 4 ^ (m - 1) := by
    have : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h4 : halfBinomSum (m + 1) = 4 * halfBinomSum m := by rw [h2, hpow, h1]
  -- Also C(2m, m) <= halfBinomSum (m + 1) since it is the last term of shiftSumAux m (m + 1)
  have hle : choose (2 * m) m ≤ halfBinomSum (m + 1) := by
    rw [halfBinomSum_eq_shiftSum]
    unfold shiftSumAux
    have ha : m + m = 2 * m := by omega
    have hb : m - m = 0 := by omega
    rw [ha, hb]
    simp
  constructor
  · omega
  · omega
