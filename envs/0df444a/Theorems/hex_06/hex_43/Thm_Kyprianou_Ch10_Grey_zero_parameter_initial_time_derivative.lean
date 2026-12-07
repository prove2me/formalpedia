-- Prove2me | Theorems.hex_06.hex_43.Thm_Kyprianou_Ch10_Grey_zero_parameter_initial_time_derivative
-- name    : Kyprianou.Ch10.Grey.zero_parameter_initial_time_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:12:22.723414+00:00
-- url     : https://prove2.me/theorems/064368ed-ff6d-50a2-bd75-98c1f1dfae82
-- title:
--   The initial-time derivative extends to zero Laplace parameter
-- statement:
--   Compare all small initial Laplace parameters to a single positive parameter whose short orbit stays small. The mean value theorem uniformly controls their time secants, and continuity in the parameter passes the estimate to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.zero_parameter_initial_time_derivative
    (U : ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (h0 : ∀ q ≥ 0, U 0 q = q)
    (hTime : ∀ q > 0, Continuous (fun t => U t q))
    (hSpace : ∀ t ≥ 0, ContinuousWithinAt (U t) (Ici 0) 0)
    (hMono : ∀ t ≥ 0, MonotoneOn (U t) (Ici 0))
    (hPos : ∀ q > 0, ∀ t ≥ 0, 0 < U t q)
    (hODE : ∀ q > 0, ∀ t ≥ 0,
      HasDerivWithinAt (fun s => U s q) (G (U t q)) (Ici 0) t)
    (hG : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0))) :
    HasDerivWithinAt (fun t => U t 0) (G 0) (Ici 0) 0 := by sorry
