-- Prove2me | Theorems.hex_45.hex_b5.Thm_Noba2021_Bridges_clineOneFromBoundedDensity
-- name    : Noba2021.Bridges.clineOneFromBoundedDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:55:55.697924+00:00
-- url     : https://prove2.me/theorems/45b5c024-5ab1-50e8-ac20-5ae445919223
-- title:
--   A bounded antitone primitive density gives the Cline1 interface
-- statement:
--   Use the exact primitive identity and secant bounds to prove local boundedness and global linear growth.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.clineOneFromBoundedDensity (f d : ℝ → ℝ) (β : ℝ) (hβ : 0 < β)
    (hf : Continuous f) (hSlopes : Slopes f β) (hd : Antitone d)
    (hB : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hprim : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) : Cline1 f d := by sorry
