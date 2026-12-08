-- Prove2me | Theorems.hex_26.hex_77.Thm_FurrerMinMax_lemma_7
-- name    : FurrerMinMax.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:52.41574+00:00
-- url     : https://prove2.me/theorems/26772af2-2b2f-5c2f-b271-04db3ec1bb15
-- title:
--   Lemma 7: weak* convergence $T_k\to T$ in $\tau_1(H_B)$ gives $\mathrm{id}_A\otimes T_k\to\mathrm{id}_A\otimes T$ weakly (corrected: $k\to\infty$)
-- statement:
--   Let $H_A,H_B$ be separable Hilbert spaces and $\{T_k\}\subset\tau_1(H_B)$ converge in the weak* topology of $\tau_1(H_B)=K(H_B)^*$ to $T\in\tau_1(H_B)$, i.e. $\operatorname{tr}(T_kK)\to\operatorname{tr}(TK)$ for every compact $K$. Then $\mathrm{id}_A\otimes T_k\to\mathrm{id}_A\otimes T$ in the weak operator topology of $L(H_A\otimes H_B)$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
-- source:
--   arXiv:1004.1386v2, Lemma 7, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 7 (arXiv:1004.1386v2, p. 13). If `T_k ∈ τ₁(H_B)` converges in the weak* topology of
`τ₁(H_B) = K(H_B)*` to `T ∈ τ₁(H_B)`, then `id_A ⊗ T_k → id_A ⊗ T` in the weak operator topology of
`L(H_A ⊗ H_B)`. -/
theorem lemma_7 {α β : Type*} [Countable α] [Countable β] (T : ℕ → Op β) (T₀ : Op β)
    (hT : ∀ k, IsTraceClass (T k)) (hT₀ : IsTraceClass T₀) (hconv : WeakStarTendsto T T₀) :
    WOTTendsto (fun k => kron (1 : Op α) (T k)) (kron (1 : Op α) T₀) := by sorry

end FurrerMinMax
