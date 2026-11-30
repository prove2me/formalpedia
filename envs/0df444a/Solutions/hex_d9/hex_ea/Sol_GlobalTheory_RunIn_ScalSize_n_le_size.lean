-- Prove2me | solution 1 for GlobalTheory.RunIn.ScalSize.n_le_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:24:38.757855+00:00
-- url     : https://prove2.me/submissions/0572b3dd-5488-4b49-9286-f83344f963ac

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RamifiedPrimePowersSizeBounds
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBoundsStatement
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunScalarsNeZeroAndLogBounded
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_RunIn_ScalSize_one_le_f
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_RunIn_ScalSize_one_le_r
import Theorems.hex_fe.hex_7e.Thm_GlobalTheory_RunIn_ScalSize_size_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.ScalSize
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunIn.ScalSize
theorem _root_.solution (w : WeightFamilies.Wt D j) : (w.n : ℝ) ≤ w.size := by
  have h := size_ge w
  have h1 : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := one_le_mul_of_one_le_of_one_le (one_le_f D) (one_le_r D)
  have h2 : (0 : ℝ) ≤ w.n := by positivity
  have h3 : (0 : ℝ) ≤ WeightAlgebra.DF w := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]
end GlobalTheory.RunIn.ScalSize
