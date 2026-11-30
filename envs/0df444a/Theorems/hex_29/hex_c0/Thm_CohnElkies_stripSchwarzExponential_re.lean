-- Prove2me | Theorems.hex_29.hex_c0.Thm_CohnElkies_stripSchwarzExponential_re
-- name    : CohnElkies.stripSchwarzExponential_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.291105+00:00
-- url     : https://prove2.me/theorems/29c0f891-6fce-453b-8a36-799d95d9a40c
-- title:
--   CohnElkies.stripSchwarzExponential_re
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
open Filter MeasureTheory Set
open scoped Interval Topology

theorem CohnElkies.stripSchwarzExponential_re (ℓ : ℝ) (z : ℂ) (y : ℝ) :
    (stripSchwarzExponential ℓ z y).re =
      Real.exp (Real.pi * (z.re - y) / (2 * ℓ)) *
        Real.cos (Real.pi * (z.im + ℓ) / (2 * ℓ)) := by sorry
