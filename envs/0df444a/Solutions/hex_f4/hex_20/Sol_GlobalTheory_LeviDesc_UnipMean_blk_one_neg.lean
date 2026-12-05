-- Prove2me | solution 1 for GlobalTheory.LeviDesc.UnipMean.blk_one_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T23:44:32.622887+00:00
-- url     : https://prove2.me/submissions/276b1ec3-47e6-4325-958d-6283b12e7057

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAverageUnipotentLocallyConstantCompactSuppor
import Theorems.hex_c6.hex_22.Thm_GlobalTheory_LeviDesc_UnipMean_blk_add
import Theorems.hex_fa.hex_71.Thm_GlobalTheory_LeviDesc_UnipMean_blk_one_zero
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.UnipMean
variable {E : Type} [Field E] [NumberField E] {n a b : ℕ} (h : a + b = n) (w : Pl E)
namespace GlobalTheory.LeviDesc.UnipMean
theorem _root_.solution (y : Matrix (Fin a) (Fin b) (w.adicCompletion E)) :
    (blk h w 1 y)⁻¹ = blk h w 1 (-y) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← blk_add, add_neg_cancel, blk_one_zero]
end GlobalTheory.LeviDesc.UnipMean
