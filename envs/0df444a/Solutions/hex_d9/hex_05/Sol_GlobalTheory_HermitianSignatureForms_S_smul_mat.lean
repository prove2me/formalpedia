-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.S_smul_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:23:56.867242+00:00
-- url     : https://prove2.me/submissions/a02c391f-7ba0-4276-bcfa-cd10d1077732

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}
namespace GlobalTheory.HermitianSignatureForms
theorem _root_.solution (c : ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    S (c • H) x y = c * S H x y := by
  unfold S
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
end GlobalTheory.HermitianSignatureForms
