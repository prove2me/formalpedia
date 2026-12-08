-- Prove2me | Theorems.hex_29.hex_2f.Thm_CatalyticLorenzRE_theorem_7
-- name    : CatalyticLorenzRE.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:56.107839+00:00
-- url     : https://prove2.me/theorems/292f3b69-fdd9-5070-914a-8e1e67e81441
-- title:
--   Theorem 7 — catalytic Lorenz monotonicity + normalization + classical Lorenz continuity + expansibility on uniform distributions ⇒ 𝔻 = Umegaki relative entropy
-- statement:
--   **Theorem 7.** Let $\mathbb D$ be a real-valued functional on finite-dimensional pairs $(\rho,\sigma)$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (every dimension, the $1\times1$ pair included), normalized by $\mathbb D(1\|1)=0$, with Lorenz-continuous classical restriction, whose associated entropy $\mathbb H(p)=\log_2d-\mathbb D(p\|u_d)$ satisfies $\mathbb H(u_k\oplus0_m)=\mathbb H(u_k)$ for all $k\ge1$, $m\ge0$. If $\mathbb D$ is catalytically Lorenz monotone ($A\otimes C\succ_L B\otimes C$ for some finite-dimensional catalyst $C=(\tau,\omega)$ with $\operatorname{supp}\tau\subseteq\operatorname{supp}\omega$ implies $\mathbb D(A)\ge\mathbb D(B)$), then $\mathbb D(\rho\|\sigma)=D(\rho\|\sigma)=\operatorname{Tr}\rho(\log_2\rho-\log_2\sigma)$ for every such pair. No continuity of $\mathbb D$ on quantum pairs, no additivity and no bound on the catalyst dimension is assumed.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: D(ρ‖σ) = Tr ρ(log₂ ρ − log₂ σ) (3) → `umegaki A = (Re Tr ρ ln ρ − Re Tr ρ ln σ)/ln 2`, matrix logarithms by functional calculus with ln 0 := 0; reason: under supp ρ ⊆ supp σ this is the paper's finite value (logarithms on supports)
--   - encoding: (29) for all k, m ∈ ℕ → k ⩾ 1, m ⩾ 0 (`ExpansibleUnif`, with `Fin.append` for u_k ⊕ 0_m); reason: u_k is defined only for k ⩾ 1; m = 0 is trivial
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Theorem 7, p. 5

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Theorem 7** (arXiv:2607.01712v4, Theorem 7, p. 5). Let `𝔻` be a real-valued functional on
finite-dimensional pairs with `supp ρ ⊆ supp σ`, normalized by `𝔻(1‖1) = 0`, with Lorenz-continuous
classical restriction, whose associated entropy (27) is expansible on uniform distributions. If `𝔻`
is catalytically Lorenz monotone, then `𝔻(ρ‖σ) = D(ρ‖σ)` (Umegaki relative entropy, bits) on every
such pair, of every dimension. -/
theorem theorem_7 (D : Pair → ℝ) (hnorm : D unitPair = 0) (hcont : LorenzCont (restr D))
    (hexp : ExpansibleUnif (restr D)) (hcat : IsCatMono D) :
    ∀ A : Pair, A.IsQ → D A = umegaki A := by sorry

end CatalyticLorenzRE
