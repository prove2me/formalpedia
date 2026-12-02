-- Prove2me | Theorems.hex_38.hex_61.Thm_DeGiorgi_sobolev_smooth
-- name    : DeGiorgi.sobolev_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:34:45.668513+00:00
-- url     : https://prove2.me/theorems/38611b10-1071-5814-9428-d22c2963de6c
-- title:
--   De Giorgi: sobolev smooth
-- statement:
--   Sobolev inequality for smooth compactly supported functions at general `p`.
--   Direct wrapper around Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WholeSpaceSobolev.lean#L67-L97
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WholeSpaceSobolev.lean#L67-L97

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.sobolev_smooth {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_cpt : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (C_gns d p) *
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by sorry
