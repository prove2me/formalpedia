-- Prove2me | Theorems.hex_35.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_smul_bb8a8ecb9ad8
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_smul_bb8a8ecb9ad8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:27.947919+00:00
-- url     : https://prove2.me/theorems/35b77fbb-6827-4606-8cc0-b6eb8cf8babd
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Orbit eval smul bb8a8ecb9ad8: P2 M Ground Theory Heights  Heights Targets Curve Orbit eval smul bb8a8ecb9ad8
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Orbit eval smul bb8a8ecb9ad8 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Orbit eval smul bb8a8ecb9ad8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveOrbitEmbedding.lean#L90-L99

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_smul_bb8a8ecb9ad8 (w : (Σ k, ι k) → ℂ) (l : K → ℂ) {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) :
    eval (fun p => l p.1 * w p) (map (Int.castRingHom ℂ) f) = (∏ k, l k ^ d k) * eval w (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveOrbit».«eval_smul» := P2M_GroundTheory_Heights__Heights_Targets_CurveOrbit_eval_smul_bb8a8ecb9ad8
