-- Prove2me | Theorems.hex_25.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_map_eq_aeval_dda9f159aeda
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_map_eq_aeval_dda9f159aeda
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:55:25.408713+00:00
-- url     : https://prove2.me/theorems/2565b3d0-522d-5ca1-9aae-0ba4693f1031
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Orbit eval map eq aeval dda9f159aeda: P2 M Ground Theory Heights  Heights Targets Curve Orbit eval map eq aeval dda9f159aeda
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Orbit eval map eq aeval dda9f159aeda construction uses the P2 M Ground Theory Heights  Heights Targets Curve Orbit eval map eq aeval dda9f159aeda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L72-L74

import Mathlib
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_d2.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotMemOfNonZeroDivisor
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.Inter
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveOrbit
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_map_eq_aeval_dda9f159aeda (w : (Σ k, ι k) → ℂ) (f : MRing ι) :
    eval w (map (Int.castRingHom ℂ) f) = aeval w f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveOrbit».«eval_map_eq_aeval» := P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_map_eq_aeval_dda9f159aeda
