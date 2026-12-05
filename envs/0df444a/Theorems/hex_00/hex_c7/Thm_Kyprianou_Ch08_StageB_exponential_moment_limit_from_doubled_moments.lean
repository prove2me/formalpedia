-- Prove2me | Theorems.hex_00.hex_c7.Thm_Kyprianou_Ch08_StageB_exponential_moment_limit_from_doubled_moments
-- name    : Kyprianou.Ch08.StageB.exponential_moment_limit_from_doubled_moments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:26:52.709613+00:00
-- url     : https://prove2.me/theorems/00c7730e-c549-5a93-8767-9470d6fc0626
-- title:
--   Passing positive exponential expectations to a limit with doubled moments
-- statement:
--   If real random variables converge in probability and their exponential moments at v and 2v converge to finite values, with the doubled exponential integrable at every index, the exponential expectation of the limit equals the limiting expectation at v.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LiminfLimsup

open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.exponential_moment_limit_from_doubled_moments {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) (h : TendstoInMeasure P F atTop G)
    (v : ℝ) (B L : ℝ)
    (hSquare : ∀ n, Integrable (fun w => Real.exp ((2*v)*F n w)) P)
    (hSecond : Tendsto (fun n => ∫ w, Real.exp ((2*v)*F n w) ∂P) atTop (𝓝 B))
    (hFirst : Tendsto (fun n => ∫ w, Real.exp (v*F n w) ∂P) atTop (𝓝 L)) :
    Integrable (fun w => Real.exp (v*G w)) P ∧
      (∫ w, Real.exp (v*G w) ∂P) = L := by sorry
