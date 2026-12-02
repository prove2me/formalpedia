-- Prove2me | Theorems.hex_25.hex_01.Thm_DeGiorgi_norm_fderiv_inversion_le_one_of_mem_outerShell
-- name    : DeGiorgi.norm_fderiv_inversion_le_one_of_mem_outerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:16.460054+00:00
-- url     : https://prove2.me/theorems/25010847-4b69-5d59-ab4e-d9e20040f723
-- title:
--   De Giorgi: norm fderiv inversion le one of mem outer Shell
-- statement:
--   The De Giorgi construction uses the norm fderiv inversion le one of mem outer Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L308-L323
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L308-L323

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.norm_fderiv_inversion_le_one_of_mem_outerShell {x : E}
    (hx : x ∈ unitBallOuterShell (d := d)) :
    ‖fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x‖ ≤ 1 := by sorry
