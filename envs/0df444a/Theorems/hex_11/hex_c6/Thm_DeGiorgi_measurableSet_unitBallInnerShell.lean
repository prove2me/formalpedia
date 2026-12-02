-- Prove2me | Theorems.hex_11.hex_c6.Thm_DeGiorgi_measurableSet_unitBallInnerShell
-- name    : DeGiorgi.measurableSet_unitBallInnerShell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:02:56.42515+00:00
-- url     : https://prove2.me/theorems/11c6d11d-d861-5617-8dfd-5adbf26a9a25
-- title:
--   De Giorgi: measurable Set unit Ball Inner Shell
-- statement:
--   The De Giorgi construction uses the measurable Set unit Ball Inner Shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L34-L37
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean#L34-L37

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

theorem DeGiorgi.measurableSet_unitBallInnerShell : MeasurableSet (unitBallInnerShell (d := d)) := by sorry
