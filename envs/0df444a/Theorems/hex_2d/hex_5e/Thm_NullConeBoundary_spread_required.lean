-- Prove2me | Theorems.hex_2d.hex_5e.Thm_NullConeBoundary_spread_required
-- name    : NullConeBoundary.spread_required
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:32:44.879048+00:00
-- url     : https://prove2.me/theorems/2d5eb05f-f383-4323-a0bd-63572b58335d
-- title:
--   Positive mean-square spectral spread is necessary for sustained seed overlap
-- statement:
--   Let $a\colon Y\to\mathbb R$ be measurable on a finite measure space $(Y,\pi)$. Suppose $\pi(a=t)=0$, and let $\psi$ be a unit eigenvector at $t$ of a symmetric complex-linear operator $S$. Fix $B>0$ and $\varepsilon<g$. There exists a radius $r>0$ such that every field $v$ with $\|v(y)\|\leq1$ almost everywhere, integrable squared overlap and spectral residual, and
--
--   $$
--   g\leq B\int |\langle\psi,v(y)\rangle|^2\,d\pi(y)+\varepsilon
--   $$
--
--   satisfies
--
--   $$
--   \int \|Sv(y)-a(y)v(y)\|^2\,d\pi(y)\geq r^2\frac{g-\varepsilon}{2B}.
--   $$
--
--   The radius is uniform across fields that pass the overlap comparison. The bound quantifies the spectral spread required for approximate area eigenvectors in the null-cone boundary analysis.
-- source:
--   Original Prove2Me boundary-saddle result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eqs. (D.48)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

theorem NullConeBoundary.spread_required {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (noAtom : ∀ᵐ y ∂π, area y ≠ t) {B ε g : ℝ} (hB : 0 < B) (he : ε < g) :
    ∃ r : ℝ, 0 < r ∧ ∀ (v : Y → H), (∀ᵐ y ∂π, ‖v y‖ ≤ 1) →
      Integrable (fun y => ‖inner ℂ ψ (v y)‖^2) π →
      Integrable (fun y => ‖S (v y) - (area y : ℂ) • v y‖^2) π →
      g ≤ B*(∫ y, ‖inner ℂ ψ (v y)‖^2 ∂π)+ε →
      r^2*((g-ε)/(2*B)) ≤ ∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π := by sorry
