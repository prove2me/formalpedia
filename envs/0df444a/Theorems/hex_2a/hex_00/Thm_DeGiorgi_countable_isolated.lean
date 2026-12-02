-- Prove2me | Theorems.hex_2a.hex_00.Thm_DeGiorgi_countable_isolated
-- name    : DeGiorgi.countable_isolated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:38.413624+00:00
-- url     : https://prove2.me/theorems/2a0013fe-3d83-5947-9877-285cdd8547fe
-- title:
--   De Giorgi: countable isolated
-- statement:
--   In ℝ, the set of isolated points of any subset S is countable.
--
--   Proof: cover by ⋃_{p,q ∈ ℚ} {unique element of S in (p,q)}.
--   Each fiber has at most one element (uniqueness), and ℚ × ℚ is countable.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L72-L92
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L72-L92

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.countable_isolated (S : Set ℝ) :
    Set.Countable {x ∈ S | ∃ ε > 0, ∀ y ∈ S, dist y x < ε → y = x} := by sorry
