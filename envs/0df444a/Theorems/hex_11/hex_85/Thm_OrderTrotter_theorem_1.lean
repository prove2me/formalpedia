-- Prove2me | Theorems.hex_11.hex_85.Thm_OrderTrotter_theorem_1
-- name    : OrderTrotter.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:25.620476+00:00
-- url     : https://prove2.me/theorems/1185a5d9-fafe-568d-8b30-2465009f1cc9
-- title:
--   Theorem 1: for translation-invariant $H$ there is $f_{H,p}:\{0,1\}^p\to\mathbb R$ with $f_{H,p}(c_j,\dots,c_{j+p-1})=\|\tilde A_{p,c,j}\|$
-- statement:
--   Let $H=\sum_{j=1}^nH_j$ be translation-invariant, $H_j=I^{\otimes(j-1)}\otimes h\otimes I^{\otimes(n-j)}$ with a Hermitian 2-qubit $h$, and let $p\ge2$ be even. Then there exists a function $f_{H,p}:\{0,1\}^p\to\mathbb R$ such that for every permutation $\pi\in S_n$ with ordering pattern $c=c(\pi)$ and every $1\le j\le n-p$,
--   $$f_{H,p}(c_j,c_{j+1},\dots,c_{j+p-1})=\|\tilde A_{p,\pi,j}\|,$$
--   the spectral norm of the error block starting at $j$ of the $\pi$-permuted $p$-th order Suzuki-Trotter formula.
--
--   Differences from the source:
--   - encoding: patterns c ∈ {0,1}^{n−1} labelling S_c (Definition 7) → permutations π ∈ S_n with c = c(π) (pattern π : ℕ → Bool, 1-based, false outside 1..n−1); reason: every c is c(π) for some π; avoids depending on the well-definedness of S_c
--   - encoding: Ã_{p,c,j} = Σ_k Σ_{L∈NC_{p+1}(j,j+k)} γ_{L,c} L with non-unique γ (Eq. (19)) → errBlock: E_{[j,min(j+p,n)]} − E_{[j+1,min(j+p,n)]}, E_W the τ^{p+1} Taylor coefficient at 0 of e^{−iH_Wτ} − (S^(p)_π with gates outside W deleted); reason: the window difference collects exactly the leading-order terms whose term support has smallest label j (route of Eq. (23)); it is the canonical value of the j-summand of (18)
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Theorem 1, p. 7

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock

set_option autoImplicit false

namespace OrderTrotter

/-- Theorem 1 (arXiv:2610.03672v1, p. 7, Eq. (21)). If `H` is translation-invariant
(`H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}`, `h` a Hermitian 2-qubit operator), then for every even
`p ≥ 2` there is a function `f_{H,p} : {0,1}^p → ℝ` such that for every `π ∈ S_n` and every
`1 ≤ j ≤ n − p`, `f_{H,p}(c(π)_j, …, c(π)_{j+p−1}) = ‖Ã_{p,π,j}‖` (spectral norm of the error
block starting at `j`). -/
theorem theorem_1 (n : ℕ) (h0 : TwoQubit) (hh : h0.IsHermitian) (p : ℕ)
    (hp : Even p) (hp2 : 2 ≤ p) :
    ∃ f : (Fin p → Bool) → ℝ, ∀ π : Equiv.Perm (Fin n), ∀ j, 1 ≤ j → j + p ≤ n →
      f (substr (pattern π) j p) = ‖errBlock n (fun _ => h0) p π j‖ := by sorry

end OrderTrotter
