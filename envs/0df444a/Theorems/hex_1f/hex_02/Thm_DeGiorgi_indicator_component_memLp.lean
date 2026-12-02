-- Prove2me | Theorems.hex_1f.hex_02.Thm_DeGiorgi_indicator_component_memLp
-- name    : DeGiorgi.indicator_component_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:05.407273+00:00
-- url     : https://prove2.me/theorems/1f0286b8-8178-5bd7-80c7-0f275962e5b3
-- title:
--   De Giorgi: indicator component mem Lp
-- statement:
--   Truncating an `L²` function by the positivity set of an a.e.-measurable
--   scalar function preserves `L²`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/PositivePartPrelude.lean#L26-L49
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/PositivePartPrelude.lean#L26-L49

import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Definitions.hex_84.hex_d6.Def_DeGiorgi_SobolevSpace_PositivePartPrelude
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.indicator_component_memLp
    {Ω : Set E} {σ g : E → ℝ}
    (hσ_aemeas : AEMeasurable σ (volume.restrict Ω))
    (hg_memLp : MemLp g 2 (volume.restrict Ω)) :
    MemLp (fun x => if 0 < σ x then g x else 0) 2 (volume.restrict Ω) := by sorry
