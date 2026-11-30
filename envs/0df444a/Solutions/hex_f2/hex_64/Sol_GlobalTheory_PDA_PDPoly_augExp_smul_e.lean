-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.augExp_smul_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:47:40.426057+00:00
-- url     : https://prove2.me/submissions/832710d2-9129-4c50-8546-74029282d59f

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_PDA_PDPoly_expTerm_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (b : B) (k : ℕ) : Q.augExp (b • Q.e k) = Q.expTerm k b := by
  rw [PDPoly.augExp, map_smul, Q.e.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.prod_single_index (Q.expTerm_zero k)]
end PDPoly
end GlobalTheory.PDA
