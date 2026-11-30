-- Prove2me | Theorems.hex_1d.hex_50.Thm_NullConeCap_signed_cycle_limit_of_independent_cap_recovery
-- name    : NullConeCap.signed_cycle_limit_of_independent_cap_recovery
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:11:05.580264+00:00
-- url     : https://prove2.me/theorems/1d50b3fd-2a24-5540-abfd-f3a3970ff3fa
-- title:
--   Eq. (5.38) — Signed cycle limit from independent cap recovery
-- statement:
--   Group the exact mutually orthogonal cut columns into finite cycles. Use one Hilbert-space representation with a direct cap vector $\psi$ supplied in the original open-state normalization and a common bounded insertion $X$. Assume norm convergence of the directly prepared cap and each fixed regulated column, vanishing fixed-column mixed defects, vanishing difference between the direct and finitely supported column masses at the same regulator, and uniform small column-mass tails outside sufficiently large fixed cycle cuts. Prove that the sums of exact columns over finite cycle cuts converge in norm to $\psi$ and that their unnormalized signed amplitudes converge to $\operatorname{Re}\langle\psi,X\psi\rangle$.
-- source:
--   Conditional regulator-to-sewing reduction for Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eq. (5.38) and the closed-cycle limit asserted in the following paragraph. https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

open Filter
open scoped InnerProductSpace Topology BigOperators

theorem NullConeCap.signed_cycle_limit_of_independent_cap_recovery
    {R ι Cycle H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] {F : Filter R} [F.NeBot]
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
      ∀ᶠ r in F, ∑ i ∈ (support r \ cut P), ‖regulated r i‖ ^ 2 ≤ ε) :
    let cap := fun P => ∑ i ∈ cut P, column i
    Tendsto cap atTop (𝓝 ψ) ∧
      Tendsto (fun P => (⟪cap P, X (cap P)⟫_ℂ).re) atTop (𝓝 ((⟪ψ, X ψ⟫_ℂ).re)) := by sorry
