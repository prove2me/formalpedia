-- Prove2me | Theorems.hex_32.hex_95.Thm_CohnElkies_normalizedRadialLogProfile_weighted_ofReal
-- name    : CohnElkies.normalizedRadialLogProfile_weighted_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:51.566518+00:00
-- url     : https://prove2.me/theorems/329505d1-74af-4fbc-a6c2-f949fb870064
-- title:
--   CohnElkies.normalizedRadialLogProfile_weighted_ofReal
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Asymptotics Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology

theorem CohnElkies.normalizedRadialLogProfile_weighted_ofReal {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hreal : IsRealValued f)
    (R a v : ℝ) :
    (Real.exp (-a * v) : ℂ) *
        (normalizedRadialLogProfile hd f R v : ℂ) =
      ((radialSurfaceArea d / radialL1Mass f * R ^ d : ℝ) : ℂ) *
        (Real.exp (((d : ℝ) - a) * v) : ℂ) *
        radialProfile hd f (R * Real.exp v) := by sorry
