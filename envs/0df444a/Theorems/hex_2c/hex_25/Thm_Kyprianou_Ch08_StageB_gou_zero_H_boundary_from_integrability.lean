-- Prove2me | Theorems.hex_2c.hex_25.Thm_Kyprianou_Ch08_StageB_gou_zero_H_boundary_from_integrability
-- name    : Kyprianou.Ch08.StageB.gou_zero_H_boundary_from_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:29:54.664805+00:00
-- url     : https://prove2.me/theorems/2c253b9b-384e-5d74-b75c-dbda723ff36f
-- title:
--   Exact Chapter 8 zero-discount OU analytic boundary
-- statement:
--   For positive mean reversion, if psi(v)/v is interval-integrable on every interval from zero to a positive point and the two H-transform weights are integrable at one positive exponent, the exact Chapter 8 zero-discount H-boundary holds with limit one, including eventual positive H-domain.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology Kyprianou.Ch08
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gou_zero_H_boundary_from_integrability (ψ : ℝ → ℝ) (r y a ν₀ : ℝ)
    (hr : 0 < r)
    (hLoc : ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v / v) volume 0 u)
    (hy : HIsIntegrable ψ r ν₀ y) (ha : HIsIntegrable ψ r ν₀ a) :
    IsGOUZeroHBoundary ψ r y a 1 := by sorry
