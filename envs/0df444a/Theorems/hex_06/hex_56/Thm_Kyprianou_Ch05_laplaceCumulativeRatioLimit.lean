-- Prove2me | Theorems.hex_06.hex_56.Thm_Kyprianou_Ch05_laplaceCumulativeRatioLimit
-- name    : Kyprianou.Ch05.laplaceCumulativeRatioLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:43:58.003628+00:00
-- url     : https://prove2.me/theorems/0656f28e-34ff-4eeb-b1c7-59c3514efd4d
-- title:
--   Dominated convergence for normalised cumulative Laplace integrals
-- statement:
--   Dominated convergence for normalised cumulative Laplace integrals
-- source:
--   Kyprianou (2006), Theorems 5.13–5.14, Abelian direction.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.laplaceCumulativeRatioLimit
    (F : Real → Real) (rho : Real) (l : Filter Real) [l.IsCountablyGenerated]
    (hF : Measurable F) (hrho : 0 ≤ rho)
    (hRatio : ∀ y : Real, 0 < y →
      Tendsto (fun x => F (x*y)/F x) l (nhds (y^rho)))
    (B : Real → Real) (hB : IntegrableOn B (Ioi 0))
    (hBound : ∀ᶠ x in l, ∀ᵐ y ∂volume.restrict (Ioi 0),
      ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ B y) :
    Tendsto (fun x => ∫ y in Ioi (0 : Real),
      Real.exp (-y)*(F (x*y)/F x)) l (nhds (Real.Gamma (1+rho))) := by sorry
