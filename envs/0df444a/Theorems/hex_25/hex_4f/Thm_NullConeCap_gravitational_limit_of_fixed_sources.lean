-- Prove2me | Theorems.hex_25.hex_4f.Thm_NullConeCap_gravitational_limit_of_fixed_sources
-- name    : NullConeCap.gravitational_limit_of_fixed_sources
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:24:40.247047+00:00
-- url     : https://prove2.me/theorems/254f8dd6-9319-4e89-a43f-705a278770c8
-- title:
--   Signed physical-cut limit from eight fixed source amplitudes and reflected mass
-- statement:
--   Suppose a regulator state is assembled from finitely supported orthogonal columns that converge in norm to the exact cut columns. Each limiting squared norm is the Gaussian area weight averaged against a probability measure on $[0,S]$. Each finite set of cycles cuts out exactly the labels it owns. Suppose the source-free squared norm tends to $Z_0$, the eight ordered amplitudes $A_a(t,l,r)$ tend to $A(t,l,r)$, and the signed regulator amplitude is given by the stated insertion identity. Define the signed combination of a two-by-two table by
--
--   $$
--   D(B)=\tfrac14\bigl(B(1,0)+B(0,1)-B(1,1)-B(0,0)\bigr).
--   $$
--
--   The exact label set is finite, and the physical complete-cycle signed amplitudes converge to
--
--   $$
--   D(A(1,\cdot,\cdot))-D(A(0,\cdot,\cdot))-\tfrac{\delta}{2} Z_0.
--   $$
-- source:
--   Original Prove2Me fixed-source transfer motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.38), https://arxiv.org/html/2611.34924v1#S5.E38.

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
open MeasureTheory Filter
open scoped Topology

theorem NullConeCap.gravitational_limit_of_fixed_sources {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]  {F : Filter κ} [F.NeBot]
    {Cycle : Type*} (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    {S b σ : ℝ} (hσ : 0 < σ)
    (μ : ι → Measure (Set.Icc (0 : ℝ) S)) [∀ i, IsProbabilityMeasure (μ i)]
    (column : κ → ι → E) (exactColumn : ι → E)
    (capWeight : ∀ i, ‖exactColumn i‖ ^ 2 = ∫ s, ((Real.exp (-s.1)) * Real.exp (-((s.1 - b)^2 / (2 * σ^2)))) ∂(μ i))
    (fixed : ∀ i, Tendsto (fun a => column a i) F (𝓝 (exactColumn i)))
    (support : κ → Finset ι) (state : κ → E) (X : E →L[ℂ] E) (δ : ℝ)
    (orth : ∀ a i j, i ≠ j → inner ℂ (column a i) (column a j) = 0)
    (outside : ∀ a i, i ∉ support a → column a i = 0)
    (assemble : ∀ a, state a = ∑ i ∈ support a, column a i)
    (A : κ → Bool → Bool → Bool → ℝ) (uncut : Bool → Bool → Bool → ℝ) (Z₀ : ℝ)
    (sourceFree : Tendsto (fun a => ‖state a‖ ^ 2) F (𝓝 Z₀))
    (sources : ∀ t l r, Tendsto (fun a => A a t l r) F (𝓝 (uncut t l r)))
    (insertion :
      let sine : (Bool → Bool → ℝ) → ℝ := fun B =>
        (B true false + B false true - B true true - B false false) / 4
      ∀ a, (inner ℂ (state a) (X (state a))).re =
        sine (A a true) - sine (A a false) - (δ / 2) * ‖state a‖ ^ 2) :
    let sine : (Bool → Bool → ℝ) → ℝ := fun B =>
        (B true false + B false true - B true true - B false false) / 4
    Finite ι ∧ Tendsto
      (fun P => let v := ∑ i ∈ cut P, exactColumn i; (inner ℂ v (X v)).re)
      atTop (𝓝 (sine (uncut true) - sine (uncut false) - (δ / 2) * Z₀)) := by sorry
