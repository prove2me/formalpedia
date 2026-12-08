-- Prove2me | solution 1 for Noba2018.Periodic.laplaceMixtureCurve
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:36:07.612905+00:00
-- url     : https://prove2.me/submissions/fa7c8d85-e0f9-49f4-bdc6-612f6b890345

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The finite mixing representation identifies every derivative of the scale
curve on the open positive half-line, regardless of its extension below zero. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (A α : ℝ) (W : ℝ → ℝ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    (∀ n : ℕ, ∀ x > 0, iteratedDeriv n W x =
      A*α^n*Real.exp (α*x) - (-1)^n*(∫ t in Ioi (0 : ℝ), t^n*Real.exp (-x*t) ∂μ)) ∧
    ∀ n : ℕ, ∀ x > 0, HasDerivAt (iteratedDeriv n W) (iteratedDeriv (n+1) W x) x := by
  let M (n : ℕ) (x : ℝ) := ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-x*t) ∂μ
  let G (n : ℕ) (x : ℝ) := A*α^n*Real.exp (α*x)-(-1)^n*M n x
  have hD (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (G n) (G (n+1) x) x := by
    have he : HasDerivAt (fun y : ℝ => Real.exp (α*y)) (α*Real.exp (α*x)) x := by
      simpa [id_eq,mul_comm] using (((hasDerivAt_id x).const_mul α).exp)
    have hm : HasDerivAt (M n) (-(M (n+1) x)) x := (laplaceMixtureDerivative μ n x hx).1
    have hh := (he.const_mul (A*α^n)).sub (hm.const_mul ((-1 : ℝ)^n))
    have hcoeff : G (n+1) x = A*α^n*(α*Real.exp (α*x))-(-1)^n*(-M (n+1) x) := by
      dsimp only [G]
      simp only [pow_succ]
      ring
    rw [hcoeff]
    exact hh
  have hform (n : ℕ) : ∀ x > 0, iteratedDeriv n W x = G n x := by
    induction n with
    | zero =>
      intro x hx
      simpa only [iteratedDeriv_zero, G, M, pow_zero, one_mul, mul_one] using hW x hx
    | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have heq : G n =ᶠ[𝓝 x] iteratedDeriv n W := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (ih y hy).symm
      exact ((hD n x hx).congr_of_eventuallyEq heq.symm).deriv
  refine ⟨hform, ?_⟩
  intro n x hx
  rw [hform (n+1) x hx]
  apply (hD n x hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hform n y hy

