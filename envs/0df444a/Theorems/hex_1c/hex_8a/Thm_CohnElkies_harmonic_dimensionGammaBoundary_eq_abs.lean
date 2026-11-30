-- Prove2me | Theorems.hex_1c.hex_8a.Thm_CohnElkies_harmonic_dimensionGammaBoundary_eq_abs
-- name    : CohnElkies.harmonic_dimensionGammaBoundary_eq_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:00.667982+00:00
-- url     : https://prove2.me/theorems/1c8a2aeb-06a7-4db4-b973-d39a17960155
-- title:
--   CohnElkies.harmonic_dimensionGammaBoundary_eq_abs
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
open Asymptotics Bornology Complex Filter Function MeasureTheory Metric Set
open scoped Filter FourierTransform Real SchwartzMap Topology

theorem CohnElkies.harmonic_dimensionGammaBoundary_eq_abs
    {d : ℕ} (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2) R y =
      lowerGammaBoundaryLog ((d : ℝ) / 2) R |y| := by sorry
