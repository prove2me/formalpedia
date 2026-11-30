-- Prove2me | Theorems.hex_1a.hex_82.Thm_CohnElkies_half_integer_gamma_product
-- name    : CohnElkies.half_integer_gamma_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:50.637979+00:00
-- url     : https://prove2.me/theorems/1a82fb14-8dfc-4a26-905f-d94f7cbe81eb
-- title:
--   CohnElkies.half_integer_gamma_product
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
open MeasureTheory
open scoped FourierTransform

theorem CohnElkies.half_integer_gamma_product (k : ℕ) (y : ℝ) :
    Complex.Gamma
        ((k : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) =
      Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) *
        ∏ j ∈ Finset.range k,
          ((j : ℂ) + (1 / 2 : ℂ) + Complex.I * (y : ℂ) / 2) := by sorry
