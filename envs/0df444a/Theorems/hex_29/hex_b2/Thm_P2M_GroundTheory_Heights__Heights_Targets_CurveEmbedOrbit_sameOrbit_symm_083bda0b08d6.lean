-- Prove2me | Theorems.hex_29.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_symm_083bda0b08d6
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_symm_083bda0b08d6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:04:51.298735+00:00
-- url     : https://prove2.me/theorems/29b2690a-c8f9-4ccd-ab63-fff990c93833
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit symm 083bda0b08d6: P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit symm 083bda0b08d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit symm 083bda0b08d6 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Embed Orbit same Orbit symm 083bda0b08d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveEmbedOrbit.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveEmbedOrbit.lean#L15-L18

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_symm_083bda0b08d6 {K : Type} {ι : K → Type} {z w : (Σ k, ι k) → ℂ} (h : SameOrbit z w) : SameOrbit w z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveEmbedOrbit».«sameOrbit_symm» := P2M_GroundTheory_Heights__Heights_Targets_CurveEmbedOrbit_sameOrbit_symm_083bda0b08d6
