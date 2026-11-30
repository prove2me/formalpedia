-- Prove2me | Theorems.hex_3f.hex_ec.Thm_GlobalTheory_FGDepth_DepthLeContent_depth_le_content
-- name    : GlobalTheory.FGDepth.DepthLeContent.depth_le_content
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:35:53.196483+00:00
-- url     : https://prove2.me/theorems/3fec7080-0390-471c-86e4-59936d380c89
-- title:
--   Depth Le Content: depth le content
-- statement:
--   The Depth Le Content construction uses the depth le content property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContent.lean#L147-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContent.lean#L147-L225

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_3b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualStatement
import Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.DepthLeContent
noncomputable section

theorem GlobalTheory.FGDepth.DepthLeContent.depth_le_content : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ))
    (κ : Type) [Fintype κ] [DecidableEq κ] (d n : κ → ℕ) (G : ∀ b, LogFGL v (d b))
    (u : ∀ b, Fin (n b) → Fin (d b) → C) (P : MvPolynomial (Σ b, Fin (n b)) C) (D : ℕ),
    P.IsHomogeneous D → (∀ b, IsSatFrame v (u b)) →
      depth G (ι := fun b => Fin (n b)) u P ≤ content v P := by sorry
