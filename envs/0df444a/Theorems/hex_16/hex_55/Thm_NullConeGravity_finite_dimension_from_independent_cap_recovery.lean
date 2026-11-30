-- Prove2me | Theorems.hex_16.hex_55.Thm_NullConeGravity_finite_dimension_from_independent_cap_recovery
-- name    : NullConeGravity.finite_dimension_from_independent_cap_recovery
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:10:45.026966+00:00
-- url     : https://prove2.me/theorems/1655a074-2fc8-515e-bf15-24003f39d636
-- title:
--   Null cone Eq. (5.38) — Finite dimension from an independently matched reflected cap
-- statement:
--   For one closed-cycle comparison, assume the fixed-label overlap and absolute-mass regulator premises, including uniform tails, for an independently supplied reflected vector $\psi$. The bounded insertion has positive uncut amplitude, and the same weighted centered insertion is recovered on the finite cycle cuts. If the paper’s nonpositive-cut estimate holds under the infinite-dimensional hypothesis, the state space is finite dimensional. The theorem relates the cap recovery estimate to the signed contradiction without assuming convergence of the signed cuts.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (5.38) and Fig. 30, conditional reduction. https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem NullConeGravity.finite_dimension_from_independent_cap_recovery {E R ι Cycle H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nonempty Cycle] [DecidableEq ι] {F : Filter R} [F.NeBot]
    (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (support : R → Finset ι)
    (direct : R → H) (regulated : R → ι → H) (ψ : H) (column : ι → H)
    (X : H →L[ℂ] H)
    (orthogonal : ∀ i j, i ≠ j → ⟪column i, column j⟫_ℂ = 0)
    (direct_limit : Tendsto direct F (𝓝 ψ))
    (column_limit : ∀ i, Tendsto (fun r => regulated r i) F (𝓝 (column i)))
    (zero_outside : ∀ r i, i ∉ support r → regulated r i = 0)
    (mixed_defect : ∀ i, Tendsto (fun r =>
      ⟪regulated r i, direct r⟫_ℂ - ⟪regulated r i, regulated r i⟫_ℂ) F (𝓝 0))
    (mass_defect : Tendsto (fun r =>
      ‖direct r‖ ^ 2 - ∑ i ∈ support r, ‖regulated r i‖ ^ 2) F (𝓝 0))
    (uniform_tail : ∀ ε : ℝ, 0 < ε → ∃ P : Finset Cycle,
      ∀ᶠ r in F, ∑ i ∈ (support r \ cut P), ‖regulated r i‖ ^ 2 ≤ ε)
    (weight mean : Finset Cycle → ℝ) (δ : ℝ)
    (positive_uncut : 0 < (⟪ψ, X ψ⟫_ℂ).re)
    (weights : ∀ P, P.Nonempty → 0 ≤ weight P)
    (cut_estimate : ¬ FiniteDimensional ℂ E → ∀ P, P.Nonempty → mean P ≤ δ / 2)
    (identify_cut : ∀ P, weight P * (mean P - δ / 2) =
      (⟪(∑ i ∈ cut P, column i), X (∑ i ∈ cut P, column i)⟫_ℂ).re) :
    FiniteDimensional ℂ E := by sorry
