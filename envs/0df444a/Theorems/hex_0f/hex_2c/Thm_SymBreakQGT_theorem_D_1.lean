-- Prove2me | Theorems.hex_0f.hex_2c.Thm_SymBreakQGT_theorem_D_1
-- name    : SymBreakQGT.theorem_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:02:05.857767+00:00
-- url     : https://prove2.me/theorems/0f2c1834-7be4-5080-bd6d-3dae7b3767a3
-- title:
--   Theorem D.1 — direct part for continuous projective representations via Q^q_{ρ,U} = (1/d)Q^q_{ρ^{⊗d},Ũ}
-- statement:
--   **Theorem D.1** (extension to continuous projective representations; arXiv:2609.11926v3,
--   SM p. 22). Let `U`, `U'` be continuous projective unitary representations of a compact Lie group
--   `G` on `ℂ^d`, `ℂ^{d'}`, `ρ`, `ρ'` arbitrary states with `Sym_{G,U}(ρ) ⊆ Sym_{G,U'}(ρ')`. If for some
--   `r > 0`, `Q^q_{ρ,U} ≥ r Q^q_{ρ',U'}` for all `q ∈ [1/2, 1]` (D.13), with
--   `Q^q_{ρ,U} = (1/d) Q^q_{ρ^{⊗d}, Ũ}`, `Ũ(g) = U(g)^{⊗d}/det U(g)` (D.1), (D.4), then for every
--   `s ∈ (0, r)` and `κ > 0` there are G-covariant channels with
--   `‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊sn⌋}‖₁ = O(n^{−1/2+κ})` (D.14). Consequently
--   `R_{U,U'}(ρ → ρ') ≥ sup{r ≥ 0 : ∀ q ∈ [1/2, 1], Q^q_{ρ,U} ≥ r Q^q_{ρ',U'}}` (D.15).
--
--   Differences from the source:
--   - encoding: compact Lie group G → Group G with a smooth charted structure modelled on a finite-dimensional ℝ-space E (LieGroup 𝓘(ℝ, E) ∞ G) and CompactSpace G; reason: Mathlib's Lie groups; same class
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - reading: generators X_i = −i∂_iU(g(θ))|_{θ=0} in exponential coordinates g(θ) = exp(iΣθ_iA_i) → tangents of g ↦ U(g)ρU(g)† at e along an arbitrary basis b of T_eG (mfderiv), the same b for input and output; reason: Mathlib has no exponential map for abstract Lie groups; the vectors ∂_{θ_i}g(0) form a basis of T_eG and every basis arises; the orbit map ignores the projective phase
--   - encoding: Q^q_ρ := q(1−q)F^{f_q}_ρ for q ∈ (0,1), extended to q = 0, 1 by continuity → the regularized closed form (A.35) on [0, 1] (QGT); reason: equals q(1−q)F^{f_q} on (0,1) and the limits (A.36) at the endpoints; same tensors
--   - encoding: R(ρ→ρ′) and sup{r ≥ 0 : …} with values in [0, ∞] → ℝ≥0∞-valued convRate / supRatio (sSup of an empty set is 0, of an unbounded set ⊤); reason: the rate can be +∞; same values
--   - encoding: matrix inequality A ≥ B in the positive-semidefinite order → (A − B).PosSemidef over ℂ (complex test vectors); reason: Loewner order on complex Hermitian matrices; same relation
--   - encoding: quantum channels (CPTP maps) on finite-dimensional systems → ℂ-linear maps with the published WildeQIT.EntBreaking.IsQuantumChannel (CP and TP); reason: standard definition; no condition added
--   - encoding: an error O(n^{−1/2+κ}) → Asymptotics.IsBigO atTop (resp. ∃ C, ∀ᶠ n, error ≤ C n^{−1/2+κ}, the supremum over the parameter ball inside); reason: definition of O(·); the sup is bounded pointwise in the parameter, avoiding a real ⨆ of an unbounded set
--   - encoding: Ũ(g) = U(g)^{⊗d}/det U(g) and (D.4) → liftRep on (ℂ^d)^{⊗d} and QGTLift = (1/d)·QGTU of Ũ at ρ^{⊗d}; reason: literal; Ũ is smooth (Cartan), so mfderiv is its derivative
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem D.1, SM p. 22 (PDF 32)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem D.1** (extension to continuous projective representations; arXiv:2609.11926v3,
SM p. 22). Let `U`, `U'` be continuous projective unitary representations of a compact Lie group
`G` on `ℂ^d`, `ℂ^{d'}`, `ρ`, `ρ'` arbitrary states with `Sym_{G,U}(ρ) ⊆ Sym_{G,U'}(ρ')`. If for some
`r > 0`, `Q^q_{ρ,U} ≥ r Q^q_{ρ',U'}` for all `q ∈ [1/2, 1]` (D.13), with
`Q^q_{ρ,U} = (1/d) Q^q_{ρ^{⊗d}, Ũ}`, `Ũ(g) = U(g)^{⊗d}/det U(g)` (D.1), (D.4), then for every
`s ∈ (0, r)` and `κ > 0` there are G-covariant channels with
`‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊sn⌋}‖₁ = O(n^{−1/2+κ})` (D.14). Consequently
`R_{U,U'}(ρ → ρ') ≥ sup{r ≥ 0 : ∀ q ∈ [1/2, 1], Q^q_{ρ,U} ≥ r Q^q_{ρ',U'}}` (D.15). -/
theorem theorem_D_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (hU : IsProjUnitaryRep U) (hU' : IsProjUnitaryRep U')
    (hUc : Continuous U) (hU'c : Continuous U')
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) (hρ : IsState ρ) (hρ' : IsState ρ')
    (hsym : Sym U ρ ⊆ Sym U' ρ') :
    (∀ r : ℝ, 0 < r → (∀ q ∈ Set.Icc (1 / 2 : ℝ) 1,
        (QGTLift 𝓘(ℝ, E) U ρ b q - (r : ℂ) • QGTLift 𝓘(ℝ, E) U' ρ' b q).PosSemidef) →
      ∀ s ∈ Set.Ioo 0 r, ∀ κ : ℝ, 0 < κ →
        ∃ En : ∀ n : ℕ, Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℂ]
            Matrix (Fin ⌊s * n⌋₊ → d') (Fin ⌊s * n⌋₊ → d') ℂ,
          (∀ n, WildeQIT.EntBreaking.IsQuantumChannel (En n)) ∧
          (∀ n, IsCovariant (collective U n) (collective U' ⌊s * n⌋₊) (En n)) ∧
          (fun n : ℕ => traceNorm (En n (ShadowTomography.UpperBound.tensorPow ρ n) - ShadowTomography.UpperBound.tensorPow ρ' ⌊s * n⌋₊)) =O[atTop]
            (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ) + κ))) ∧
    supRatioFamily (QGTLift 𝓘(ℝ, E) U ρ b) (QGTLift 𝓘(ℝ, E) U' ρ' b) ≤ convRate U U' ρ ρ' := by sorry

end SymBreakQGT
