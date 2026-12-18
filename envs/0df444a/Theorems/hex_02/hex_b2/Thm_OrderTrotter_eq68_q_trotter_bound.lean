-- Prove2me | Theorems.hex_02.hex_b2.Thm_OrderTrotter_eq68_q_trotter_bound
-- name    : OrderTrotter.eq68_q_trotter_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:37.5567+00:00
-- url     : https://prove2.me/theorems/02b29a2b-ced1-51a1-b753-cb1fc0c3869f
-- title:
--   q-Trotter error bound, Eq. (68): $\|\mathcal A_{c,n}\|\le\|\mathcal A_{c,k_0}\|+\sum_{k=k_0+q,\dots,n}(\|C^{[L]}_{k,q}-F^{[L]}_{k,q}\|+\beta^{[L]}_{F,k,q}+\beta^{[L]}_{C,k,q})$
-- statement:
--   Let $H=\sum_{j=1}^nH_j$ be a 1D nearest-neighbour Hamiltonian on $n+1$ qubits, $H_j=I^{\otimes(j-1)}\otimes h_j\otimes I^{\otimes(n-j)}$ with Hermitian 2-qubit $h_j$, and let $S(\tau)=\prod_{\ell=1}^Me^{-i\alpha_\ell\tau H_{j_\ell}}$ (forward product, real $\alpha_\ell$) be any product formula. Write $U_k=e^{-iH_{[1,k]}\tau}$, $S_k$ for $S$ with every gate of label $>k$ deleted, $\mathcal A_{c,k}=U_k-S_k$ (so $\mathcal A_{c,n}=e^{-iH\tau}-S(\tau)$), $F^{[L]}_{k,q}=e^{iH_{[k-L+1,k-q]}\tau}e^{-iH_{[k-L+1,k]}\tau}$, $C^{[L]}_{k,q}$ for the gate product $S_{k-q}^\dagger S_k$ with every gate of label $\le k-L$ deleted,
--   $$\beta^{[L]}_{F,k,q}=\int_0^\tau(\tau-s)\big\|[H_{k-L},e^{isH_{[k-L+1,k-q]}}H_{[k-q+1,k]}e^{-isH_{[k-L+1,k-q]}}]\big\|\,ds,\qquad \beta^{[L]}_{C,k,q}=\sum_{1\le\ell\le M_k,\ j_\ell=k-L}\big\|[W^{[L]}_{\ell-1,q},G_\ell]\big\|,$$
--   where $S_k=G_1\cdots G_{M_k}$ and $W^{[L]}_{\ell,q}$ is the sliced recursion (66) from $W^{[L]}_{0,q}=I$. Then for every $\tau\ge0$, all integers $1\le q\le L\le n$ and the unique $k_0\in\{L-q+1,\dots,L\}$ with $q\mid n-k_0$,
--   $$\|\mathcal A_{c,n}\|\le\|\mathcal A_{c,k_0}\|+\sum_{k=k_0+q,k_0+2q,\dots,n}\big(\|C^{[L]}_{k,q}-F^{[L]}_{k,q}\|+\beta^{[L]}_{F,k,q}+\beta^{[L]}_{C,k,q}\big),$$
--   in the spectral norm. With $L=p+q+v$ (Eq. (70)) this is the $(q,v)$-Trotter error bound.
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - generalization: the product formula S^(p)_c (Suzuki, permuted) → an arbitrary gate list (j_ℓ, α_ℓ) with real α_ℓ, S(τ) = ∏_ℓ e^{−iα_ℓτH_{j_ℓ}} in forward order (a label outside 1..n gives an identity gate); reason: Section IV states that the analysis 'applies to arbitrary product formulas' (p. 8); the Suzuki formulas are gate lists
--   - generalization: slice size L = p + q + v, v ≥ 0 (Eq. (70)) → every integer L with q ≤ L ≤ n; reason: L = p + q + v is one such L (the bound needs L ≤ n for k₀ to exist); the source statement is the specialization
--   - encoding: 'the unique k₀ ∈ {L−q+1,…,L} with q | n−k₀'; sum over k = k₀+q, …, n → any k₀ with L−q+1 ≤ k₀ ≤ L and q ∣ n−k₀ (there is exactly one); sum over k = k₀ + i·q, i = 1, …, (n−k₀)/q; reason: same index set
--   - encoding: deleting a gate = replacing it by I (Eqs. (28), (34)) → the gate is removed from the gate list; the other gates keep their order and coefficients; reason: same product
--   - encoding: labels k − L, k − q, k − L + 1 as integers → natural-number arithmetic; reason: the hypotheses give q ≤ L < k, so no truncation occurs
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, q-Trotter error bound, Eq. (68), p. 12

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula
import Definitions.hex_4d.hex_0d.Def_OrderTrotter_Increments

set_option autoImplicit false

namespace OrderTrotter

/-- The q-Trotter error bound, Eq. (68) (arXiv:2610.03672v1, p. 12). For the 1D nearest-neighbour
chain with Hermitian local terms `H_1, …, H_n`, an arbitrary product formula
`S(τ) = ∏_{ℓ=1}^{M} e^{−iα_ℓτH_{j_ℓ}}` (gate list `gs`), every `τ ≥ 0`, all integers
`1 ≤ q ≤ L ≤ n`, and the unique `k₀ ∈ {L − q + 1, …, L}` with `q ∣ n − k₀`:
`‖A_{c,n}‖ ≤ ‖A_{c,k₀}‖ + ∑_{k = k₀+q, k₀+2q, …, n}
(‖C^{[L]}_{k,q} − F^{[L]}_{k,q}‖ + β^{[L]}_{F,k,q} + β^{[L]}_{C,k,q})`,
where `A_{c,k} = U_k − S_k` (`A_{c,n} = e^{−iHτ} − S(τ)`), `F^{[L]}_{k,q}` is Eq. (61),
`C^{[L]}_{k,q}` is `S_{k−q}†S_k` with every gate of label `≤ k − L` deleted, and
`β^{[L]}_{F,k,q}`, `β^{[L]}_{C,k,q}` are the explicit right-hand sides of Eqs. (63) and (67).
The sum runs over `k = k₀ + i q`, `i = 1, …, (n − k₀)/q`. With `L = p + q + v` (Eq. (70)) this is
the `(q, v)`-Trotter error bound. -/
theorem eq68_q_trotter_bound (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h)
    (gs : GateList) (τ : ℝ) (hτ : 0 ≤ τ) (q L : ℕ) (hq : 1 ≤ q) (hqL : q ≤ L) (hLn : L ≤ n)
    (k₀ : ℕ) (hk₀ : L - q + 1 ≤ k₀) (hk₀L : k₀ ≤ L) (hdiv : q ∣ n - k₀) :
    ‖accErr n h gs n τ‖ ≤ ‖accErr n h gs k₀ τ‖ +
      ∑ i ∈ Finset.Icc 1 ((n - k₀) / q),
        (‖circIncSl n h gs (k₀ + i * q) q L τ - evolIncSl n h (k₀ + i * q) q L τ‖ +
          betaF n h (k₀ + i * q) q L τ + betaC n h gs (k₀ + i * q) q L τ) := by sorry

end OrderTrotter
