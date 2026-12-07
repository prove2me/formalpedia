-- Prove2me | solution 2 for GlobalTheory.T.exists_const_stabiliserLog_bound_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:44:53.497468+00:00
-- url     : https://prove2.me/submissions/dd893e62-671e-4735-ab4e-da0bfd8720c9

import Mathlib
import Definitions.hex_ba.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyA
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_06.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonnegConstDiscriminantTermLeBudgetFamilyAStatement
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_77.hex_56.Thm_GlobalTheory_exists_nonneg_const_discriminant_term_le_budget_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) C := by
  first | exact @GlobalTheory.exists_nonneg_const_discriminant_term_le_budget_family | exact GlobalTheory.exists_nonneg_const_discriminant_term_le_budget_family | (intros; apply GlobalTheory.exists_nonneg_const_discriminant_term_le_budget_family <;> assumption)
end _root_.GlobalTheory.T
