-- Prove2me | Theorems.hex_0b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_trans_8a1913ca39a3
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_trans_8a1913ca39a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:02:58.535017+00:00
-- url     : https://prove2.me/theorems/0b223de4-afef-50af-a321-c2987a6cf34e
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit trans 8a1913ca39a3: P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit trans 8a1913ca39a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit trans 8a1913ca39a3 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit trans 8a1913ca39a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveEmbedOrbit.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveEmbedOrbit.lean#L20-L24

import Mathlib
import Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
import Definitions.hex_b3.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveEmbedOrbit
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
open GroundTheory.Heights₂.Heights.Targets.CurveEmbedOrbit

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_trans_8a1913ca39a3 {K : Type} {ι : K → Type} {z w u : (Σ k, ι k) → ℂ} (h1 : SameOrbit z w)
    (h2 : SameOrbit w u) : SameOrbit z u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveEmbedOrbit».«sameOrbit_trans» := P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_trans_8a1913ca39a3
