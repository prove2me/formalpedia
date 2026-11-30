-- Prove2me | Theorems.hex_09.hex_98.Thm_CohnElkies_lowerGammaBoundaryCapped_central_poisson_shift_integrable
-- name    : CohnElkies.lowerGammaBoundaryCapped_central_poisson_shift_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:00.667982+00:00
-- url     : https://prove2.me/theorems/09984b29-12ff-4d4f-ba3b-83322cb304c5
-- title:
--   CohnElkies.lowerGammaBoundaryCapped_central_poisson_shift_integrable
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

theorem CohnElkies.lowerGammaBoundaryCapped_central_poisson_shift_integrable
    {d : ℕ} (hd : 0 < d) (R D s : ℝ) :
    Integrable (fun T : ℝ =>
      stripPoissonKernel 0 T *
        lowerGammaBoundaryCapped ((d : ℝ) / 2) R D
          (s - ((d : ℝ) / 2) * T)) := by sorry
