-- Prove2me | Theorems.hex_22.hex_cc.Thm_Noba2021_Bridges_localDensityCorrection
-- name    : Noba2021.Bridges.localDensityCorrection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:33:54.589617+00:00
-- url     : https://prove2.me/theorems/22ccc13a-519a-5fca-af28-e09006b81e09
-- title:
--   Almost-everywhere local density correction with preserved primitives
-- statement:
--   Replace a locally bounded density on an open segment by a continuous representative on the larger domain, preserving its interval integrals and bounds.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.localDensityCorrection (d e c : ℝ → ℝ) (a : ℝ)
    (he : DensityOn d e (Ioi 0))
    (hc : ContinuousOn c (Ioi 0))
    (hae : c =ᵐ[volume.restrict (Ioo (0:ℝ) a)] e) :
    DensityOn d ((Ioo (0:ℝ) a).piecewise c e) (Ioi 0) := by sorry
