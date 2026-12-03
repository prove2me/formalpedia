-- Prove2me | Theorems.hex_48.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isAlgebraic_segre_ratio_1e09bd28e99c
-- name    : P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isAlgebraic_segre_ratio_1e09bd28e99c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:00:40.698163+00:00
-- url     : https://prove2.me/theorems/4883c650-2bac-50ca-970f-55428adccf91
-- title:
--   P2 M Ground Theory Heights  Heights Targets Segre Chart is Algebraic segre ratio 1e09bd28e99c: P2 M Ground Theory Heights  Heights Targets Segre Chart is Algebraic segre ratio 1e09bd28e99c
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Segre Chart is Algebraic segre ratio 1e09bd28e99c construction uses the P2 M Ground Theory Heights  Heights Targets Segre Chart is Algebraic segre ratio 1e09bd28e99c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L76-L81

import Mathlib
import Definitions.hex_7b.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveClosedPointChart
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.SegreChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isAlgebraic_segre_ratio_1e09bd28e99c [CharZero Ω] {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1)
    (f : ∀ k, ι k) (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) (g : ∀ k, ι k) :
    IsAlgebraic ℚ (segre y ⟨(), g⟩ / segre y ⟨(), f⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«SegreChart».«isAlgebraic_segre_ratio» := P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isAlgebraic_segre_ratio_1e09bd28e99c
