-- Prove2me | Theorems.hex_34.hex_46.Thm_CatalyticLorenzRE_remark_8
-- name    : CatalyticLorenzRE.remark_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:21.400927+00:00
-- url     : https://prove2.me/theorems/3446b8e4-95c8-52ec-8783-faa7c9d13285
-- title:
--   Remark 8 — Theorem 7 with monotonicity imposed only for full-rank qubit catalysts
-- statement:
--   **Remark 8** (as a theorem). Let $\mathbb D$ be a real-valued functional on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, normalized by $\mathbb D(1\|1)=0$, with Lorenz-continuous classical restriction and associated entropy expansible on uniform distributions. Suppose only that $A\otimes(\tau,\omega)\succ_LB\otimes(\tau,\omega)$ implies $\mathbb D(A)\ge\mathbb D(B)$ whenever $\tau,\omega$ are positive definite $2\times2$ density matrices (full-rank qubit catalysts). Then $\mathbb D=D$ (Umegaki, bits) on every finite-dimensional pair with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: D(ρ‖σ) = Tr ρ(log₂ ρ − log₂ σ) (3) → `umegaki A = (Re Tr ρ ln ρ − Re Tr ρ ln σ)/ln 2`, matrix logarithms by functional calculus with ln 0 := 0; reason: under supp ρ ⊆ supp σ this is the paper's finite value (logarithms on supports)
--   - encoding: (29) for all k, m ∈ ℕ → k ⩾ 1, m ⩾ 0 (`ExpansibleUnif`, with `Fin.append` for u_k ⊕ 0_m); reason: u_k is defined only for k ⩾ 1; m = 0 is trivial
--   - encoding: "monotonicity for comparisons with full-rank qubit catalyst pairs" → `IsCatMonoQubit`: for all τ, ω positive definite trace-one 2×2 complex matrices, A ⊗ (τ,ω) ≻_L B ⊗ (τ,ω) ⇒ D B ≤ D A; reason: the remark's hypothesis, which replaces catalytic monotonicity in Theorem 7
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Remark 8, p. 6

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Remark 8** (arXiv:2607.01712v4, Remark 8, p. 6). Theorem 7 holds when monotonicity is imposed
only for comparisons with full-rank qubit catalyst pairs: if `A ⊗ (τ,ω) ≻_L B ⊗ (τ,ω)` implies
`𝔻(A) ⩾ 𝔻(B)` for all positive definite qubit states `τ, ω`, and `𝔻` is normalized, has
Lorenz-continuous classical restriction and expansible associated entropy on uniform
distributions, then `𝔻 = D` on every finite-dimensional pair with `supp ρ ⊆ supp σ`. -/
theorem remark_8 (D : Pair → ℝ) (hnorm : D unitPair = 0) (hcont : LorenzCont (restr D))
    (hexp : ExpansibleUnif (restr D)) (hcat : IsCatMonoQubit D) :
    ∀ A : Pair, A.IsQ → D A = umegaki A := by sorry

end CatalyticLorenzRE
