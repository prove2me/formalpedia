-- Prove2me | Theorems.hex_31.hex_bc.Thm_RennerSymIndep_theorem_1
-- name    : RennerSymIndep.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:51.039249+00:00
-- url     : https://prove2.me/theorems/31bce6de-aadc-544a-bdca-c3744ce5a9c4
-- title:
--   Theorem 1: global exponential quantum de Finetti theorem, $\|\operatorname{tr}_k(\rho^{n+k})-\int\rho^n_\nu d\nu\|_1\le3e^{-k(r+1)/(n+k)+d\ln k}$
-- statement:
--   Let $n,k,r\in\mathbb N$ with $k\ge1$ and let $\mathcal H=\mathbb C^I$ be a $d$-dimensional Hilbert space ($d=|I|$). For any density operator $\rho^{n+k}$ on $\mathrm{Sym}^{n+k}(\mathcal H)$ there exist a measure $d\nu$ on the set $\mathcal V$ of one-dimensional projectors on $\mathcal H$ and an integrable family of density operators $\rho^n_\nu$ on $\mathrm{Sym}^n(\mathcal H)$ such that, for every $\nu\in\mathcal V$, $\rho^n_\nu$ has support on the space spanned by all $\binom n{n-r}$-i.i.d. vectors in $\nu$, and
--   $$\Big\|\operatorname{tr}_k(\rho^{n+k})-\int\rho^n_\nu\,d\nu\Big\|_1\le3e^{-\frac{k(r+1)}{n+k}+d\ln k}.$$
--   Furthermore, if $\rho^{n+k}$ has rank one, then every $\rho^n_\nu$ ($\nu\in\mathcal V$) has rank one. The three conclusions hold for the same measure and family.
--
--   Differences from the source:
--   - encoding: n, k, r ∈ N with the bound 3e^{−k(r+1)/(n+k) + d ln k} → premise 0 < k; reason: excludes only k = 0, where d ln k is undefined (and Lean's Real.log 0 = 0 must not decide it); under the convention ln 0 = −∞ the k = 0 bound would be 0 and false (n = 2, r = 0, d = 2, ρ = |Ψ⟩⟨Ψ| with Ψ = (|01⟩ + |10⟩)/√2 is pure and not ν ⊗ ν). The proof treats k = 1 as trivial and uses k ≥ 2 (p. 7)
--   - reading: the binomial (n choose n−r) → m = n − r with natural subtraction (m = 0 when r ≥ n); reason: for r ≥ n every vector is (n choose 0)-i.i.d. and the claim holds trivially; r < n is the substantive range and both are covered
--   - reading: a measure dν and the integral ∫ρ^n_ν dν → any measure μ on 𝒱 (Borel σ-algebra of the subspace topology) and the conclusion that the family ν ↦ ρ^n_ν is μ-integrable; reason: the paper's integral presupposes that it exists; the measure need not be a probability measure (the proof's dν has mass ≤ 1)
--   - encoding: density operator on Sym^m(H); ρ^n_ν has support on the span → positive semidefinite, trace one and range ⊆ Sym^m(H); range(ρ^n_ν) ⊆ span of the (n choose n−r)-i.i.d. vectors; reason: footnote 14 (p. 6): 'on Sym^N(H)' means supported on it; support = range for a Hermitian operator
--   - encoding: ν^{⊗m} ⊗ id^{⊗(n−m)} in the definition of (n m)-i.i.d. vectors → ν^{⊗m} on the first m tensor factors; reason: as printed: ν^{⊗m} is the left factor; the existential permutation makes the choice of positions irrelevant
--   - reading: 'if ρ^{n+k} has rank one then the same is true for the operators ρ^n_ν' → rank ρ = 1 → ∀ ν ∈ 𝒱, rank ρ^n_ν = 1 (every ν, not μ-almost every ν); reason: the sentence quantifies over the whole family, as the support clause does
--   - encoding: a d-dimensional (complex) Hilbert space H, H^{⊗m}, operators on it → H = ℂ^I = EuclideanSpace ℂ I with I a finite type, d = Fintype.card I; H^{⊗m} = EuclideanSpace ℂ (Fin m → I); operators are matrices indexed by Fin m → I; reason: every d-dimensional complex Hilbert space is unitarily isomorphic to ℂ^I with |I| = d, and every clause is invariant under such an isomorphism
--   - encoding: operator-valued integral ∫ … dμ → matIntegral, the entrywise Bochner integral, with MatIntegrable (every entry integrable); reason: on the finite-dimensional space of matrices this is the Bochner integral of the operator-valued function for any norm; integrability is entrywise integrability
-- source:
--   arXiv:quant-ph/0703069v1, Theorem 1, p. 6

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_3a.hex_63.Def_RennerSymIndep_IIDVectors

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory

namespace RennerSymIndep

/-- Theorem 1 (arXiv:quant-ph/0703069v1, p. 6), the global (exponential) quantum de Finetti
theorem. Let `n, k, r ∈ ℕ` with `k ≥ 1` and let `H = ℂ^I` be `d`-dimensional (`d = |I|`). For every
density operator `ρ` on `Sym^{n+k}(H)` there are a measure `μ = dν` on the set `𝒱` of
one-dimensional projectors on `H` and an integrable family `(ρ^n_ν)_{ν ∈ 𝒱}` of density operators on
`Sym^n(H)` such that, for every `ν ∈ 𝒱`, `ρ^n_ν` is supported on the span of all
`(n choose n−r)`-i.i.d. vectors in `ν`, and
`‖tr_k(ρ) − ∫ ρ^n_ν dν‖₁ ≤ 3 exp(−k(r+1)/(n+k) + d ln k)`.
Furthermore, if `ρ` has rank one, every `ρ^n_ν` has rank one. -/
theorem theorem_1 {I : Type*} [Fintype I] [DecidableEq I] (n k r : ℕ) (hk : 0 < k)
    (ρ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) (hρ : IsDensityOnSym ρ) :
    ∃ (μ : Measure (RankOneProj I)) (σ : RankOneProj I → Matrix (Fin n → I) (Fin n → I) ℂ),
      MatIntegrable μ σ ∧
      (∀ ν : RankOneProj I, IsDensityOnSym (σ ν) ∧ opRange (σ ν) ≤ iidSpan ν.1 n (n - r)) ∧
      traceNorm (ptraceLast n k ρ - matIntegral μ σ) ≤
        3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
          (Fintype.card I : ℝ) * Real.log (k : ℝ)) ∧
      (ρ.rank = 1 → ∀ ν : RankOneProj I, (σ ν).rank = 1) := by sorry

end RennerSymIndep
