-- Prove2me | Theorems.hex_22.hex_1f.Thm_ConstructiveMOE_lemma_B_2
-- name    : ConstructiveMOE.lemma_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:37.644377+00:00
-- url     : https://prove2.me/theorems/221f7d7a-f134-5c13-bb93-c9a4c7285acf
-- title:
--   Lemma B.2 — product Haagerup bounds $\|T_{A,\mathrm{free}}\|\le J\|A\|_{hs}$ and $\|L_{v,\mathrm{free}}\|\le(2\sqrt\gamma)^\ell\|v\|_2$
-- statement:
--   Consider $[F_k^\gamma]^\ell$ with $k,\gamma,\ell\ge1$, and let $K=2\gamma k$, $N=K^\ell$. For every $N\times N$ zero-diagonal hermitian $A$,
--   $$\|T_{A,\mathrm{free}}\|\le J\|A\|_{hs},\qquad J=\sqrt{(K+16\gamma^2)^\ell-K^\ell},$$
--   and for every $v\in\mathbb C^N$, $\|L_{v,\mathrm{free}}\|\le(2\sqrt\gamma)^\ell\|v\|_2$ (operator norms on $\ell^2([F_k^\gamma]^\ell)$).
--
--   Differences from the source:
--   - encoding: $[F_k^\gamma]^\ell=\prod_\beta\prod_\alpha F_k^{(\alpha,\beta)}$, tuples $s_\beta=(j_\beta,\alpha_\beta,\xi_\beta)$ with $\xi_\beta\in\{\pm1\}$ → the group `Fin ℓ → Fin γ → FreeGroup (Fin k)`, tuples `Fin ℓ → Fin k × Fin γ × Bool` (`true` is $+1$), 0-based indices; reason: Lean convention; the same group and the same $N=(2\gamma k)^\ell$ tuples
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Lemma B.2, p. 14

import Mathlib
import Definitions.hex_2b.hex_d6.Def_ConstructiveMOE_FreePowers

open Matrix

namespace ConstructiveMOE

/-- **Lemma B.2** (consequence of [CY22, Proposition 3.2]), Shou–Gorshkov, arXiv:2609.23946v2,
p. 14. Consider `[F_k^γ]^ℓ` (`k, γ, ℓ ≥ 1`), `K = 2γk`, `N = K^ℓ`. For every `N × N` zero-diagonal
hermitian `A`, `‖T_{A,free}‖ ≤ J ‖A‖_hs` with `J = ((K + 16γ²)^ℓ − K^ℓ)^{1/2}` (B.5), and for every
`v ∈ C^N`, `‖L_{v,free}‖ ≤ (2√γ)^ℓ ‖v‖₂` (B.6) (operator norms on `ℓ²([F_k^γ]^ℓ)`). -/
theorem lemma_B_2 (k γ ℓ : ℕ) (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ) :
    (∀ A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ, A.IsHermitian → (∀ s, A s s = 0) →
      ‖TAfreeB A‖ ≤ Jconst k γ ℓ * hsNorm A) ∧
    ∀ v : Tup k γ ℓ → ℂ, ‖LvFree v‖ ≤ (2 * Real.sqrt γ) ^ ℓ * vecNorm v := by sorry

end ConstructiveMOE
