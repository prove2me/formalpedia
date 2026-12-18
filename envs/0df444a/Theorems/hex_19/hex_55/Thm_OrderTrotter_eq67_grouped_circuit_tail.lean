-- Prove2me | Theorems.hex_19.hex_55.Thm_OrderTrotter_eq67_grouped_circuit_tail
-- name    : OrderTrotter.eq67_grouped_circuit_tail
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:55.137833+00:00
-- url     : https://prove2.me/theorems/1955e21c-a1a4-54ad-bd85-48b9bf4b4ccd
-- title:
--   Grouped circuit-tail bound, Eq. (67): $\|C_{k,q}-C^{[L]}_{k,q}\|\le\sum_{j_\ell=k-L}\|[W^{[L]}_{\ell-1,q},G_\ell]\|$
-- statement:
--   For the chain with Hermitian local terms, any product formula $S$ (gate list with real coefficients), $1\le q\le L$, $L+1\le k\le n$ and every $\tau$: write $S_k=G_1\cdots G_{M_k}$ and let $W^{[L]}_{\ell,q}$ follow the recursion (66) from $W^{[L]}_{0,q}=I$ ($W^{[L]}_{\ell-1,q}G_\ell$ if $k-q<j_\ell\le k$, $G_\ell^\dagger W^{[L]}_{\ell-1,q}G_\ell$ if $k-L<j_\ell\le k-q$, unchanged if $j_\ell\le k-L$). Then $W^{[L]}_{M_k,q}=C^{[L]}_{k,q}$ and
--   $$\|C_{k,q}-C^{[L]}_{k,q}\|\le\sum_{1\le\ell\le M_k,\ j_\ell=k-L}\big\|[W^{[L]}_{\ell-1,q},G_\ell]\big\|=:\beta^{[L]}_{C,k,q},$$
--   where $C_{k,q}=S_{k-q}^\dagger S_k$ and $C^{[L]}_{k,q}$ is that gate product with every gate of label $\le k-L$ deleted.
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - generalization: the product formula S^(p)_c (Suzuki, permuted) → an arbitrary gate list (j_ℓ, α_ℓ) with real α_ℓ, S(τ) = ∏_ℓ e^{−iα_ℓτH_{j_ℓ}} in forward order (a label outside 1..n gives an identity gate); reason: Section IV states that the analysis 'applies to arbitrary product formulas' (p. 8); the Suzuki formulas are gate lists
--   - generalization: τ > 0 (Definitions 5-6) / τ ≥ 0 → every real τ; reason: the identity holds for every real τ; restricting to τ ≥ 0 gives the source statement
--   - reading: Eq. (67), with 'W^{[L]}_{M_k,q} = C^{[L]}_{k,q}' stated with (66) (p. 12) → the item asserts both the identity and the bound; reason: the identity is the paper's own claim linking the recursion to C^{[L]}_{k,q}
--   - encoding: deleting a gate = replacing it by I (Eqs. (28), (34)) → the gate is removed from the gate list; the other gates keep their order and coefficients; reason: same product
--   - encoding: labels k − L, k − q, k − L + 1 as integers → natural-number arithmetic; reason: the hypotheses give q ≤ L < k, so no truncation occurs
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Grouped circuit-tail bound, Eq. (67), p. 12

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- Eq. (67) (arXiv:2610.03672v1, p. 12). For the chain with Hermitian local terms, an arbitrary
product formula (gate list `gs`), `1 ≤ q ≤ L`, `L + 1 ≤ k ≤ n` and every `τ`: writing
`S_k = G_1 ⋯ G_{M_k}` and `W^{[L]}_{ℓ,q}` for the sliced recursion (66) from `W^{[L]}_{0,q} = I`,
`W^{[L]}_{M_k,q} = C^{[L]}_{k,q}` and
`‖C_{k,q} − C^{[L]}_{k,q}‖ ≤ ∑_{1 ≤ ℓ ≤ M_k, j_ℓ = k−L} ‖[W^{[L]}_{ℓ−1,q}, G_ℓ]‖ = β^{[L]}_{C,k,q}`,
where `C_{k,q} = S_{k−q}† S_k` and `C^{[L]}_{k,q}` is that gate product with every gate of label
`≤ k − L` deleted. -/
theorem eq67_grouped_circuit_tail (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (q L k : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) (hLk : L + 1 ≤ k) (hkn : k ≤ n)
    (τ : ℝ) :
    Wsl n h gs k q L τ (gatesUpTo gs k).length = circIncSl n h gs k q L τ ∧
    ‖circInc n h gs k q τ - circIncSl n h gs k q L τ‖ ≤ betaC n h gs k q L τ := by sorry

end OrderTrotter
