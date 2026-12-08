-- Prove2me | Theorems.hex_1d.hex_31.Thm_WangWildeExactCost_proposition_18
-- name    : WangWildeExactCost.proposition_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:22.830111+00:00
-- url     : https://prove2.me/theorems/1d31c45b-515a-5d54-80ad-956c43740f1c
-- title:
--   Proposition 18 — $\log_2[2^{nE_\kappa(N)}-1]\le E_{\rm PPT}(N,n)\le\log_2\frac{2^{(n+1)E_\kappa(N)}-1}{2^{E_\kappa(N)}-1}$, and $E_{\rm PPT}(N,n)=0$ if $E_\kappa(N)=0$
-- statement:
--   Let $N_{A\to B}$ be a quantum channel and $n\ge1$. If $E_\kappa(N)>0$, the $n$-shot exact sequential simulation cost satisfies
--   $$\log_2\bigl[2^{nE_\kappa(N)}-1\bigr]\le E_{\rm PPT}(N_{A\to B},n)\le\log_2\frac{2^{(n+1)E_\kappa(N)}-1}{2^{E_\kappa(N)}-1}=\log_2\sum_{\ell=0}^{n}2^{\ell E_\kappa(N)}.$$
--   If $E_\kappa(N)=0$, then $E_{\rm PPT}(N_{A\to B},n)=0$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: (2^{(n+1)E_κ} − 1)/(2^{E_κ} − 1) → the geometric sum Σ_{ℓ=0}^{n} 2^{ℓE_κ} in [0, ∞]; reason: equal for 0 < E_κ < ∞ (the paper's own (192)); when E_κ = ∞ (allowed by "E_κ(N) > 0") the printed fraction is ∞/∞ and the sum is ∞
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 18, p. 18

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 18** (arXiv:1809.09592v2, p. 18, Eqs. (181)-(182)). For every channel `N_{A→B}` and
`n ≥ 1`: if `E_κ(N) > 0` then `log₂[2^{nE_κ(N)} − 1] ≤ E_PPT(N, n) ≤
log₂[(2^{(n+1)E_κ(N)} − 1)/(2^{E_κ(N)} − 1)] = log₂ Σ_{ℓ=0}^{n} 2^{ℓE_κ(N)}`; if `E_κ(N) = 0` then
`E_PPT(N, n) = 0`. -/
theorem proposition_18 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N)
    (n : ℕ) (hn : 1 ≤ n) :
    (0 < kappaChannel N →
      log2E (exp2E (((n : ℝ) : EReal) * kappaChannel N) - 1) ≤ seqCostN N n ∧
        seqCostN N n ≤
          log2E (∑ ℓ ∈ Finset.range (n + 1), exp2E (((ℓ : ℝ) : EReal) * kappaChannel N))) ∧
    (kappaChannel N = 0 → seqCostN N n = 0) := by sorry

end WangWildeExactCost
