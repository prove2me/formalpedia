-- Prove2me | Theorems.hex_0b.hex_04.Thm_OrderTrotter_eq22_leading_order_bound
-- name    : OrderTrotter.eq22_leading_order_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:36:17.919484+00:00
-- url     : https://prove2.me/theorems/0b04d481-e883-5bd6-91f4-d5c8f6c07b9b
-- title:
--   Leading-order bound, Eq. (22): $\|\tilde A_{p,c}\|\le\tau^{p+1}\sum_j\|\tilde A_{p,c,j}\|=\tau^{p+1}[\sum_{j\le n-p}f_{H,p}(c_j,\dots)+b_{H,p}(c)]$
-- statement:
--   Let $H$ be translation-invariant with Hermitian $h$, $p\ge2$ even, $\tau\ge0$, $\pi\in S_n$ with $c=c(\pi)$, and $f$ a function with $f(c_j,\dots,c_{j+p-1})=\|\tilde A_{p,\pi,j}\|$ for $1\le j\le n-p$ (Eq. (21)). Then $\tilde A_{p,\pi}=\tau^{p+1}\sum_{j=1}^n\tilde A_{p,\pi,j}$ (Eqs. (18)-(19)), and
--   $$\|\tilde A_{p,\pi}\|\le\tau^{p+1}\sum_{j=1}^n\|\tilde A_{p,\pi,j}\|=\tau^{p+1}\Big[\sum_{j=1}^{n-p}f(c_j,\dots,c_{j+p-1})+b_{H,p}(c)\Big],\qquad b_{H,p}(c)=\sum_{j=n-p+1}^n\|\tilde A_{p,\pi,j}\|$$
--   (if $n\le p$ all blocks are end windows).
--
--   Differences from the source:
--   - encoding: Ã_{p,c,j} = Σ_k Σ_{L∈NC_{p+1}(j,j+k)} γ_{L,c} L with non-unique γ (Eq. (19)) → errBlock: E_{[j,min(j+p,n)]} − E_{[j+1,min(j+p,n)]}, E_W the τ^{p+1} Taylor coefficient at 0 of e^{−iH_Wτ} − (S^(p)_π with gates outside W deleted); reason: the window difference collects exactly the leading-order terms whose term support has smallest label j (route of Eq. (23)); it is the canonical value of the j-summand of (18)
--   - encoding: patterns c ∈ {0,1}^{n−1} labelling S_c (Definition 7) → permutations π ∈ S_n with c = c(π) (pattern π : ℕ → Bool, 1-based, false outside 1..n−1); reason: every c is c(π) for some π; avoids depending on the well-definedness of S_c
--   - reading: Eq. (22) with ˜A_{p,c} = τ^{p+1}Σ_j ˜A_{p,c,j} (Eqs. (18)-(19)) → the item also asserts the block decomposition leadErr = τ^{p+1}Σ_j errBlock j; reason: with the canonical blocks the decomposition is a statement, not a definition; the triangle inequality of (22) rests on it
--   - generalization: f = f_{H,p} of Theorem 1 (identity (21) for every c) → any f satisfying (21) for the given π; reason: f_{H,p} satisfies it; the conclusion uses (21) only for this π
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Leading-order bound, Eq. (22), p. 7

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock

set_option autoImplicit false

namespace OrderTrotter

/-- Eq. (22) (arXiv:2610.03672v1, p. 7). For a translation-invariant chain with Hermitian `h`,
even `p ≥ 2`, `τ ≥ 0`, `π ∈ S_n`, and any `f` with `f(c_j, …, c_{j+p−1}) = ‖Ã_{p,π,j}‖` for
`1 ≤ j ≤ n − p` (Eq. (21)):
the leading-order error decomposes into blocks, `Ã_{p,π} = τ^{p+1} ∑_{j=1}^{n} Ã_{p,π,j}`;
`‖Ã_{p,π}‖ ≤ τ^{p+1} ∑_{j=1}^{n} ‖Ã_{p,π,j}‖`; and
`∑_{j=1}^{n} ‖Ã_{p,π,j}‖ = ∑_{j=1}^{n−p} f(c_j, …, c_{j+p−1}) + b_{H,p}(c)` with
`b_{H,p}(c) = ∑_{j=n−p+1}^{n} ‖Ã_{p,π,j}‖` (all blocks are end windows when `n ≤ p`). -/
theorem eq22_leading_order_bound (n : ℕ) (h0 : TwoQubit) (hh : h0.IsHermitian) (p : ℕ)
    (hp : Even p) (hp2 : 2 ≤ p) (τ : ℝ) (hτ : 0 ≤ τ) (π : Equiv.Perm (Fin n))
    (f : (Fin p → Bool) → ℝ)
    (hf : ∀ j, 1 ≤ j → j + p ≤ n →
      f (substr (pattern π) j p) = ‖errBlock n (fun _ => h0) p π j‖) :
    leadErr n (fun _ => h0) p π τ =
        ((τ ^ (p + 1) : ℝ) : ℂ) • ∑ j ∈ Finset.Icc 1 n, errBlock n (fun _ => h0) p π j ∧
      ‖leadErr n (fun _ => h0) p π τ‖ ≤
        τ ^ (p + 1) * ∑ j ∈ Finset.Icc 1 n, ‖errBlock n (fun _ => h0) p π j‖ ∧
      ∑ j ∈ Finset.Icc 1 n, ‖errBlock n (fun _ => h0) p π j‖ =
        ∑ j ∈ Finset.Icc 1 (n - p), f (substr (pattern π) j p) +
          ∑ j ∈ Finset.Icc (n - p + 1) n, ‖errBlock n (fun _ => h0) p π j‖ := by sorry

end OrderTrotter
