-- Prove2me | Theorems.hex_06.hex_ca.Thm_SymBreakQGT_theorem_C_1
-- name    : SymBreakQGT.theorem_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:03.948859+00:00
-- url     : https://prove2.me/theorems/06ca8d8b-5d5d-5983-bd5d-58ae72c4349f
-- title:
--   Theorem C.1 — direct part: every s < r is achieved with error O(n^{−1/2+κ}); R(ρ→ρ′) ≥ sup{…}
-- statement:
--   **Theorem C.1** (direct part; arXiv:2609.11926v3, SM p. 17). Let `U`, `U'` be (nonprojective,
--   differentiable) unitary representations of a compact Lie group `G` on `ℂ^d`, `ℂ^{d'}`, and `ρ`, `ρ'`
--   arbitrary states with `Sym_G(ρ) ⊆ Sym_G(ρ')` and, for some `r > 0`, `Q^q_ρ ≥ r Q^q_ρ'` for all
--   `q ∈ [1/2, 1]` (C.1). Then for every `s ∈ (0, r)` and `κ > 0` there are G-covariant channels `E_n`
--   with `‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊sn⌋}‖₁ = O(n^{−1/2+κ})` (C.2). Consequently
--   `R(ρ → ρ') ≥ sup{r ≥ 0 | ∀ q ∈ [1/2, 1], Q^q_ρ ≥ r Q^q_ρ'}` (C.3).
--
--   Differences from the source:
--   - encoding: compact Lie group G → Group G with a smooth charted structure modelled on a finite-dimensional ℝ-space E (LieGroup 𝓘(ℝ, E) ∞ G) and CompactSpace G; reason: Mathlib's Lie groups; same class
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: U differentiable → MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d→d→ℂ) of the matrix entries of U; reason: differentiability of a matrix-valued map on a manifold
--   - reading: generators X_i = −i∂_iU(g(θ))|_{θ=0} in exponential coordinates g(θ) = exp(iΣθ_iA_i) → tangents of g ↦ U(g)ρU(g)† at e along an arbitrary basis b of T_eG (mfderiv), the same b for input and output; reason: Mathlib has no exponential map for abstract Lie groups; the vectors ∂_{θ_i}g(0) form a basis of T_eG and every basis arises; the orbit map ignores the projective phase
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: quantum channels (CPTP maps) on finite-dimensional systems → ℂ-linear maps with the published WildeQIT.EntBreaking.IsQuantumChannel (CP and TP); reason: standard definition; no condition added
--   - encoding: an error O(n^{−1/2+κ}) → Asymptotics.IsBigO atTop (resp. ∃ C, ∀ᶠ n, error ≤ C n^{−1/2+κ}, the supremum over the parameter ball inside); reason: definition of O(·); the sup is bounded pointwise in the parameter, avoiding a real ⨆ of an unbounded set
--   - reading: (nonprojective) unitary representations → IsUnitaryRep and differentiable; reason: the standing assumption of Section II A (p. 2)
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem C.1, SM p. 17 (PDF 27)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem C.1** (direct part; arXiv:2609.11926v3, SM p. 17). Let `U`, `U'` be (nonprojective,
differentiable) unitary representations of a compact Lie group `G` on `ℂ^d`, `ℂ^{d'}`, and `ρ`, `ρ'`
arbitrary states with `Sym_G(ρ) ⊆ Sym_G(ρ')` and, for some `r > 0`, `Q^q_ρ ≥ r Q^q_ρ'` for all
`q ∈ [1/2, 1]` (C.1). Then for every `s ∈ (0, r)` and `κ > 0` there are G-covariant channels `E_n`
with `‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊sn⌋}‖₁ = O(n^{−1/2+κ})` (C.2). Consequently
`R(ρ → ρ') ≥ sup{r ≥ 0 | ∀ q ∈ [1/2, 1], Q^q_ρ ≥ r Q^q_ρ'}` (C.3). -/
theorem theorem_C_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (hU : IsUnitaryRep U) (hU' : IsUnitaryRep U')
    (hUd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j))
    (hU'd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, d' → d' → ℂ) (fun g (i j : d') => U' g i j))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) (hρ : IsState ρ) (hρ' : IsState ρ')
    (hsym : Sym U ρ ⊆ Sym U' ρ') :
    (∀ r : ℝ, 0 < r → (∀ q ∈ Set.Icc (1 / 2 : ℝ) 1,
        (QGTU 𝓘(ℝ, E) U ρ b q - (r : ℂ) • QGTU 𝓘(ℝ, E) U' ρ' b q).PosSemidef) →
      ∀ s ∈ Set.Ioo 0 r, ∀ κ : ℝ, 0 < κ →
        ∃ En : ∀ n : ℕ, Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℂ]
            Matrix (Fin ⌊s * n⌋₊ → d') (Fin ⌊s * n⌋₊ → d') ℂ,
          (∀ n, WildeQIT.EntBreaking.IsQuantumChannel (En n)) ∧
          (∀ n, IsCovariant (collective U n) (collective U' ⌊s * n⌋₊) (En n)) ∧
          (fun n : ℕ => traceNorm (En n (ShadowTomography.UpperBound.tensorPow ρ n) - ShadowTomography.UpperBound.tensorPow ρ' ⌊s * n⌋₊)) =O[atTop]
            (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ) + κ))) ∧
    supRatioFamily (QGTU 𝓘(ℝ, E) U ρ b) (QGTU 𝓘(ℝ, E) U' ρ' b) ≤ convRate U U' ρ ρ' := by sorry

end SymBreakQGT
