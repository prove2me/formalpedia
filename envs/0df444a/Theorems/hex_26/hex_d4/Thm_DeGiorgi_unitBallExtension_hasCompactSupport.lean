-- Prove2me | Theorems.hex_26.hex_d4.Thm_DeGiorgi_unitBallExtension_hasCompactSupport
-- name    : DeGiorgi.unitBallExtension_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:32.787824+00:00
-- url     : https://prove2.me/theorems/26d436d9-262d-5f99-b1d4-7a6c89f7c8f3
-- title:
--   De Giorgi: unit Ball Extension has Compact Support
-- statement:
--   The De Giorgi construction uses the unit Ball Extension has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L539-L543
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L539-L543

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.unitBallExtension_hasCompactSupport (u : E → ℝ) :
    HasCompactSupport (unitBallExtension (d := d) u) := by sorry
