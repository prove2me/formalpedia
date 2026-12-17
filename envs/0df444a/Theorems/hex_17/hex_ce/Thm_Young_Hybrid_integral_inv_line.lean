-- Prove2me | Theorems.hex_17.hex_ce.Thm_Young_Hybrid_integral_inv_line
-- name    : Young.Hybrid.integral_inv_line
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:07.00456+00:00
-- url     : https://prove2.me/theorems/17ce80dd-fa39-5bc0-994a-b3527719a9b3
-- title:
--   Int _l^r du/(beta + iu) = arctan(r/beta) - arctan(l/beta) - (i/2)(log(beta^2 + r^2) - log(beta^2 + l^2))
-- statement:
--   $\int _l^r du/(\beta  + iu) = arctan(r/\beta ) - arctan(l/\beta ) - (i/2)(log(\beta ^2 + r^2) - log(\beta ^2 + l^2))$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ContourShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ContourShift.lean#L25-L64

import Mathlib

open MeasureTheory Set Complex Filter Topology intervalIntegral

theorem Young.Hybrid.integral_inv_line {β : ℝ} (hβ : β ≠ 0) (l r : ℝ) :
    ∫ u in l..r, 1 / ((β : ℂ) + u * I) =
      ((Real.arctan (r / β) - Real.arctan (l / β) : ℝ) : ℂ) -
        I * (((Real.log (β ^ 2 + r ^ 2) - Real.log (β ^ 2 + l ^ 2)) / 2 : ℝ) : ℂ) := by sorry
