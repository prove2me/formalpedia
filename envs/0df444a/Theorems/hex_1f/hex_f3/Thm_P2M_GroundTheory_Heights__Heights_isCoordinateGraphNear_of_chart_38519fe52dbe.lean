-- Prove2me | Theorems.hex_1f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_isCoordinateGraphNear_of_chart_38519fe52dbe
-- name    : P2M_GroundTheory_Heights__Heights_isCoordinateGraphNear_of_chart_38519fe52dbe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:53:39.571307+00:00
-- url     : https://prove2.me/theorems/1ff32dec-05b4-4bdc-a7a6-445ad174c8b4
-- title:
--   P2 M Ground Theory Heights  Heights is Coordinate Graph Near of chart 38519fe52dbe: P2 M Ground Theory Heights  Heights is Coordinate Graph Near of chart 38519fe52dbe
-- statement:
--   The P2 M Ground Theory Heights  Heights is Coordinate Graph Near of chart 38519fe52dbe construction uses the P2 M Ground Theory Heights  Heights is Coordinate Graph Near of chart 38519fe52dbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCurveCoordinateGraph.lean#L12-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PCurveCoordinateGraph.lean#L12-L76

import Mathlib
import Definitions.hex_06.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveCoordinateGraph
import Definitions.hex_1f.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveRegularOffCentre
import Definitions.hex_42.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveCoordinateGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ComplexSets Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_isCoordinateGraphNear_of_chart_38519fe52dbe {n : ℕ} {X : Set (Fin n → ℂ)} {x : Fin n → ℂ}
    (A : (Fin n → ℂ) →L[ℂ] ℂ) (O : Set ℂ) (V : Set (Fin n → ℂ)) (g : ℂ → Fin n → ℂ)
    (hO : IsOpen O) (hV : IsOpen V) (hxV : x ∈ V) (hxX : x ∈ X) (hg : AnalyticOnNhd ℂ g O)
    (hAg : ∀ y ∈ O, A (g y) = y) (hXV : X ∩ V = g '' O) : IsCoordinateGraphNear X x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isCoordinateGraphNear_of_chart» := P2M_GroundTheory_Heights__Heights_isCoordinateGraphNear_of_chart_38519fe52dbe
