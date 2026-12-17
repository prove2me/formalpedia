-- Prove2me | solution 1 for GlobalTheory.T.del_dbar_additive_complexLinear_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:17.078198+00:00
-- url     : https://prove2.me/submissions/8b5ebee1-d4d8-4d24-bd14-e742a1f7df41

import Mathlib
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_c1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOneStatement
import Theorems.hex_72.hex_84.Thm_GlobalTheory_CxForm_HolAtlas_del_dbar_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] (n : ℕ) (A : HolAtlas M n), (A.del 1 = 0 ∧ A.dbar 1 = 0) ∧
    ∀ (c : ℂ) (α β : A.Fld), A.IsForm α → A.IsForm β →
      A.del (α + β) = A.del α + A.del β ∧ A.dbar (α + β) = A.dbar α + A.dbar β ∧
      A.del (c • α) = c • A.del α ∧ A.dbar (c • α) = c • A.dbar α := by
  first | exact @GlobalTheory.CxForm.HolAtlas.del_dbar_linear | exact GlobalTheory.CxForm.HolAtlas.del_dbar_linear | (intros; apply GlobalTheory.CxForm.HolAtlas.del_dbar_linear <;> assumption)
end _root_.GlobalTheory.T
