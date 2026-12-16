-- Prove2me | solution 1 for GlobalTheory.MinorCoef.exp_isKC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:32:21.384647+00:00
-- url     : https://prove2.me/submissions/1ddad7f7-f83e-4e73-8d4d-a877f4f2fe3c

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
import Theorems.hex_6f.hex_bd.Thm_GlobalTheory_MinorCoef_isKC_eq_fromBlocks
import Theorems.hex_88.hex_9f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_fromBlocks
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MinorCoef
variable {P Q R S : ℕ}
namespace GlobalTheory.MinorCoef
theorem _root_.solution {Y : Mat R S} (hY : IsKC Y) :
    NormedSpace.exp Y = Matrix.fromBlocks (NormedSpace.exp Y.toBlocks₁₁) 0 0 (NormedSpace.exp Y.toBlocks₂₂) := by
  conv_lhs => rw [isKC_eq_fromBlocks hY]
  exact Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_fromBlocks _ _
end GlobalTheory.MinorCoef
