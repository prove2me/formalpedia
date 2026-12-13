-- Prove2me | Theorems.hex_1b.hex_8e.Thm_ManjiJung2026RS_formula_2
-- name    : ManjiJung2026RS.formula_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:22.898258+00:00
-- url     : https://prove2.me/theorems/1b8e914b-12e7-5b47-b481-6bfcd9874b83
-- title:
--   Formula (2): the phase form of P_n on the two branches
-- statement:
--   For θ in (0, π/4] and t = 2cos θ ± √(2cos 2θ), P_n(-t^2/2) = t^n |e^{iθ} - t| sin(nθ + arg(e^{iθ} - t)) / sin θ.
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Formula (2)

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem formula_2 (n : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 (Real.pi / 4)) (t : ℝ)
    (ht : t = 2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ)) ∨
      t = 2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ))) :
    (P n).eval (-t ^ 2 / 2) = t ^ n * ‖Complex.exp (θ * Complex.I) - t‖ *
      Real.sin (n * θ + Complex.arg (Complex.exp (θ * Complex.I) - t)) / Real.sin θ := by
  sorry

end ManjiJung2026RS
