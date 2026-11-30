-- Prove2me | Theorems.hex_25.hex_92.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_ratio_eq_zero_04971689c4c3
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_ratio_eq_zero_04971689c4c3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:04.976177+00:00
-- url     : https://prove2.me/theorems/2592c60e-603e-50d2-aadb-219b85e0a990
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval ratio eq zero 04971689c4c3: P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval ratio eq zero 04971689c4c3
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval ratio eq zero 04971689c4c3 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Points aeval ratio eq zero 04971689c4c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L60-L80

import Mathlib
import Definitions.hex_eb.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphPoints
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftGraphPoints
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_ratio_eq_zero_04971689c4c3 {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}
    (hw : w ∈ mcPts (mCoordIdeal y)) (c : ∀ k, ι k) (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (hwc : ∀ k, w ⟨k, c k⟩ ≠ 0) {F : MRing ι} (hF : aeval (fun p => y p / y ⟨p.1, c p.1⟩) F = 0) :
    aeval (fun p => w p / w ⟨p.1, c p.1⟩) F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphPoints».«aeval_ratio_eq_zero» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_aeval_ratio_eq_zero_04971689c4c3
