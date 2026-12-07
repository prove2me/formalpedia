-- Prove2me | Theorems.hex_25.hex_3c.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_support_strictTransform_union
-- name    : PositivityTheory.ResPlug.WeightsCompactStabilizer.support_strictTransform_union
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:36:01.279348+00:00
-- url     : https://prove2.me/theorems/253cb7f8-7a8d-5fc6-b821-7ef51afbfcb8
-- title:
--   Weights Compact Stabilizer: support strict Transform union
-- statement:
--   The Weights Compact Stabilizer construction uses the support strict Transform union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/SupportStrictTransformUnion.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/SupportStrictTransformUnion.lean#L23-L35

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open FunctorialResolution

theorem PositivityTheory.ResPlug.WeightsCompactStabilizer.support_strictTransform_union {X X₁ : Scheme.{0}} [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((strictTransform π Z D).support : Set X₁) ∪ π.base ⁻¹' (Z.support : Set X) =
      π.base ⁻¹' (D.support : Set X) ∪ π.base ⁻¹' (Z.support : Set X) := by sorry
