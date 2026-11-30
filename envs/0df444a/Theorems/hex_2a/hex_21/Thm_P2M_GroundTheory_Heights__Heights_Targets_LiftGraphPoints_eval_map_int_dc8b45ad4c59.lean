-- Prove2me | Theorems.hex_2a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_eval_map_int_dc8b45ad4c59
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_eval_map_int_dc8b45ad4c59
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:01:52.616305+00:00
-- url     : https://prove2.me/theorems/2a21eb1d-d6e4-5b63-b181-cd7079577c82
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Points eval map int dc8b45ad4c59: P2 M Ground Theory Heights  Heights Targets Lift Graph Points eval map int dc8b45ad4c59
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Points eval map int dc8b45ad4c59 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Points eval map int dc8b45ad4c59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphPoints.lean#L36-L38

import Mathlib
import Definitions.hex_eb.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphPoints
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
import Theorems.hex_ac.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_eval_map_int_69a681756d31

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

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_eval_map_int_dc8b45ad4c59 {σ : Type} (z : σ → ℂ) (f : MvPolynomial σ ℤ) :
    eval z (map (Int.castRingHom ℂ) f) = aeval z f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphPoints».«eval_map_int» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphPoints_eval_map_int_dc8b45ad4c59
