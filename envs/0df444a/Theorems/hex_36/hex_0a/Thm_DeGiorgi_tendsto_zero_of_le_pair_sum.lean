-- Prove2me | Theorems.hex_36.hex_0a.Thm_DeGiorgi_tendsto_zero_of_le_pair_sum
-- name    : DeGiorgi.tendsto_zero_of_le_pair_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:51.927051+00:00
-- url     : https://prove2.me/theorems/360a2f36-7dc6-5427-81d0-4896d698d2a9
-- title:
--   De Giorgi: tendsto zero of le pair sum
-- statement:
--   The De Giorgi construction uses the tendsto zero of le pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L720-L726
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L720-L726

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.tendsto_zero_of_le_pair_sum
    {b : ℕ × ℕ → ℝ≥0∞} {a : ℕ → ℝ≥0∞}
    (hb : ∀ nm : ℕ × ℕ, b nm ≤ a nm.1 + a nm.2)
    (ha : Tendsto a atTop (nhds 0)) :
    Tendsto b atTop (nhds 0) := by sorry
