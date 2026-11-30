-- Prove2me | Theorems.hex_43.hex_5c.Thm_GlobalTheory_DepthCount_hasSubst_col
-- name    : GlobalTheory.DepthCount.hasSubst_col
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:10:43.524278+00:00
-- url     : https://prove2.me/theorems/435c51d6-8526-4942-bf94-f08be7e2a46b
-- title:
--   Depth Count: has Subst col
-- statement:
--   The Depth Count construction uses the has Subst col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeFormalGroupDeterminantPowDepthOfRadii.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeFormalGroupDeterminantPowDepthOfRadii.lean#L24-L26

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightSubstNonneg
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixVariablesDeterminantPowMonomialShapeStatement
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadii
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthCount
variable {C : Type} [Field C]

theorem GlobalTheory.DepthCount.hasSubst_col {i : ℕ} (b : Fin i) :
    HasSubst (fun a : Fin i => (X ⟨b, a⟩ : MvPowerSeries (Σ _ : Fin i, Fin i) C)) := by sorry
