-- Prove2me | Theorems.hex_41.hex_b6.Thm_DeGiorgi_inversion_image_unitBallInnerShell
-- name    : DeGiorgi.inversion_image_unitBallInnerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:02:56.382523+00:00
-- url     : https://prove2.me/theorems/41b6e15e-3ea8-5bd8-b578-9da981310ad7
-- title:
--   De Giorgi: inversion image unit Ball Inner Shell
-- statement:
--   The De Giorgi construction uses the inversion image unit Ball Inner Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L109-L119
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L109-L119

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

theorem DeGiorgi.inversion_image_unitBallInnerShell :
    EuclideanGeometry.inversion (0 : E) 1 '' unitBallInnerShell (d := d) =
      unitBallOuterShell (d := d) := by sorry
