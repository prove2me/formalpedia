-- Prove2me | Theorems.hex_22.hex_cf.Thm_UpperTheory_hasModerateGrowth_constantTerm
-- name    : UpperTheory.hasModerateGrowth_constantTerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:52:41.429513+00:00
-- url     : https://prove2.me/theorems/22cf557e-eefd-5172-9d30-6928bfe5d262
-- title:
--   Upper Theory: has Moderate Growth constant Term
-- statement:
--   The Upper Theory construction uses the has Moderate Growth constant Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/HasModerateGrowthConstantTerm.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/HasModerateGrowthConstantTerm.lean#L7-L27

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_7e.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasModerateGrowthConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.hasModerateGrowth_constantTerm :
    ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) (φ : AdelicGLn.AdelicGL K n → ℂ), HasModerateGrowth φ → HasModerateGrowth (constantTerm r φ) := by sorry
