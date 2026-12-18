-- Prove2me | Theorems.hex_10.hex_15.Thm_OrderTrotter_lemma_6
-- name    : OrderTrotter.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:23.043239+00:00
-- url     : https://prove2.me/theorems/10151a2a-8f48-5839-8057-fdec776d3e4c
-- title:
--   Lemma 6: $F_k(\tau)=\mathcal T\exp[-i\int_0^\tau e^{isH_{[1,k-1]}}H_ke^{-isH_{[1,k-1]}}ds]$
-- statement:
--   For the chain with Hermitian local terms and $1\le k\le n$, the evolution increment $F_k(\tau)=U_{k-1}(\tau)^\dagger U_k(\tau)$ is the time-ordered exponential
--   $$F_k(\tau)=\mathcal T\exp\Big[-i\int_0^\tau e^{isH_{[1,k-1]}}H_ke^{-isH_{[1,k-1]}}\,ds\Big],$$
--   i.e. the unique solution of $F(0)=I$, $\frac{dF}{d\tau}=-i\,e^{i\tau H_{[1,k-1]}}H_ke^{-i\tau H_{[1,k-1]}}F(\tau)$ (later times to the left, Eq. (40)): $F_k$ solves this initial-value problem for every real $\tau$, and every solution equals $F_k$.
--
--   Differences from the source:
--   - encoding: T exp[−i∫_0^τ X(s) ds] → the unique solution of F(0) = I, F′(τ) = −iX(τ)F(τ) (both existence for F_k and uniqueness are asserted); reason: the time-ordered exponential with later times to the left is by definition this solution
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - generalization: τ > 0 (Definitions 5-6) / τ ≥ 0 → every real τ; reason: the identity holds for every real τ; restricting to τ ≥ 0 gives the source statement
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 6, p. 10

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 6 (arXiv:2610.03672v1, p. 10, Eqs. (39)-(40)). For the chain with Hermitian local terms
and `1 ≤ k ≤ n`, the evolution increment `F_k(τ) = U_{k−1}(τ)† U_k(τ)` is the time-ordered
exponential `T exp[−i ∫_0^τ e^{isH_[1,k−1]} H_k e^{−isH_[1,k−1]} ds]`, i.e. the unique solution of
`F(0) = I`, `dF/dτ = −i e^{iτH_[1,k−1]} H_k e^{−iτH_[1,k−1]} F(τ)` (later times to the left):
`F_k` solves this initial-value problem, and every solution equals `F_k`. -/
theorem lemma_6 (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    evolInc n h k 1 0 = 1 ∧
    (∀ τ : ℝ, HasDerivAt (fun t => evolInc n h k 1 t)
      ((-Complex.I) • (evol (Hsum n h 1 (k - 1)) (-τ) * term n h k *
        evol (Hsum n h 1 (k - 1)) τ) * evolInc n h k 1 τ) τ) ∧
    ∀ G : ℝ → Op n, G 0 = 1 →
      (∀ τ : ℝ, HasDerivAt G ((-Complex.I) • (evol (Hsum n h 1 (k - 1)) (-τ) * term n h k *
        evol (Hsum n h 1 (k - 1)) τ) * G τ) τ) →
      ∀ τ : ℝ, G τ = evolInc n h k 1 τ := by sorry

end OrderTrotter
