-- Prove2me | Theorems.hex_34.hex_11.Thm_NullConeClock_radial_weyl_focusing_diverges
-- name    : NullConeClock.radial_weyl_focusing_diverges
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:40:07.722644+00:00
-- url     : https://prove2.me/theorems/34117c42-cd87-5896-881f-47623e2a4bec
-- title:
--   Quadratic growth of zero-point focusing on a regular nonzero state
-- statement:
--   Partition a radial interval with positive lower endpoint into N equal cells of width l. Use Baraiya’s two specified smearings with the radial Gram and canonical commutator integrals. On a nonzero regular vector for a real-linear smeared field with orthogonal cells, let Q(N) bound the positive unsubtracted sum of squares on every orthonormal family of N test pairs. The proof gives the lower bound with leading factor (π/√10)(ℏ/κ)‖ψ‖² log(L/ε)/l² and relative error of order l/ε. In particular Q(N) tends to positive infinity.
-- source:
--   Vishal Singh Baraiya, null clock obstruction, Lemma 1. The hypotheses specify the test-space Gram form, orthogonality of disjoint cells, the canonical commutator on the regular state, and the positive Weyl-ordered form. The proof evaluates the physical-cell integrals by substitution and derives the zero-point estimate. A different operator ordering requires its own analysis. https://doi.org/10.5281/zenodo.24577549

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Real intervalIntegral Finset Filter
open scoped Topology

theorem NullConeClock.radial_weyl_focusing_diverges {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε L ℏ κ : ℝ)
    (hε : 0 < ε) (hL : ε < L) (hℏ : 0 < ℏ) (hκ : 0 < κ) (ψ : H) (hψ : ψ ≠ 0)
    (x y : (N : ℕ) → Fin N → E) (T : E → H) (Tsub : ∀ u v, T (u-v) = T u-T v)
    (Tsmul : ∀ (r : ℝ) u, T (r • u) = (r : ℂ) • T u) (Q : ℕ → ℝ) :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let l := fun N : ℕ => (L-ε)/(N:ℝ)
    let o := fun N (i : ℕ) => ε+(i:ℝ)*l N
    let τ := fun N i z => (z-o N i)/l N
    let gram := fun N i (p q : ℝ → ℝ) => ∫ z in o N i..(o N i+l N), z^3*(p (τ N i z)*q (τ N i z))
    let f := fun N i z => z*u (τ N i z)
    let g := fun N i z => z*v (τ N i z)
    let br := fun N i => (1/(2*κ)) * ∫ z in o N i..(o N i+l N),
      deriv (f N i) z*g N i z + u (τ N i z)*(∫ j in o N i..z, v (τ N i j))
    (∀ (N : ℕ) (i : Fin N), ‖x N i‖^2 = gram N i u u ∧ inner ℝ (x N i) (y N i) = gram N i u v ∧
        ‖y N i‖^2 = gram N i v v ∧ 2*(inner ℂ (T (x N i)) (T (y N i))).im = ℏ*br N i*‖ψ‖^2) →
    (∀ (N : ℕ) (i j : Fin N), i ≠ j → inner ℝ (x N i) (x N j) = 0 ∧ inner ℝ (x N i) (y N j) = 0 ∧
        inner ℝ (y N i) (x N j) = 0 ∧ inner ℝ (y N i) (y N j) = 0) →
    (∀ (N : ℕ) (z : Fin N × Bool → E), Orthonormal ℝ z →
        (∑ i : Fin N, (‖T (z (i,false))‖^2 + ‖T (z (i,true))‖^2)/4) ≤ Q N) →
    (∃ C > 0, ∀ᶠ N in atTop, ‖ψ‖^2 * ((Real.pi/Real.sqrt 10)*(ℏ/κ)) *
        ((1-C*(l N/ε))/(1+C*(l N/ε))) * Real.log (L/ε) / ((1+l N/(2*ε))*(l N)^2) ≤ Q N) ∧
    Tendsto Q atTop atTop := by sorry
