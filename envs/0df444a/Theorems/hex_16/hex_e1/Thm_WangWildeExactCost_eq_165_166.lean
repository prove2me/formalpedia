-- Prove2me | Theorems.hex_16.hex_e1.Thm_WangWildeExactCost_eq_165_166
-- name    : WangWildeExactCost.eq_165_166
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:21.096225+00:00
-- url     : https://prove2.me/theorems/16e169ea-695d-5ba3-b70f-837ffeea938f
-- title:
--   Eqs. (165)-(166) — $E^{(1)}_{\rm PPT}(N^{\otimes n})\le E_{\rm PPT}(N,n)$ and $E^{(p)}_{\rm PPT}(N)\le E_{\rm PPT}(N)$
-- statement:
--   For every quantum channel $N_{A\to B}$ and every integer $n\ge1$,
--   $$E^{(1)}_{\rm PPT}\bigl((N_{A\to B})^{\otimes n}\bigr)\le E_{\rm PPT}(N_{A\to B},n),\qquad(165)$$
--   which in turn implies $E^{(p)}_{\rm PPT}(N_{A\to B})\le E_{\rm PPT}(N_{A\to B})$ (166).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
--   - encoding: E^(1)_PPT(N^{⊗n}) for the tensor-power channel N^{⊗n} → oneShotCostChoi (choiPow N n), the one-shot cost of the target Choi kernel (J^N)^{⊗n}; reason: Eq. (118) depends on N^{⊗n} only through N^{⊗n}(Γ_{R^nA^n}) = (J^N)^{⊗n} (Eqs. (115)-(116)); same value
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eqs. (165)-(166), p. 16

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Eqs. (165)-(166)** (arXiv:1809.09592v2, p. 16). For every channel `N_{A→B}` and integer `n ≥ 1`,
`E^{(1)}_PPT(N^{⊗n}) ≤ E_PPT(N, n)`, and hence `E^{(p)}_PPT(N) ≤ E_PPT(N)`. -/
theorem eq_165_166 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N) :
    (∀ n : ℕ, 1 ≤ n → oneShotCostChoi (choiPow N n) ≤ seqCostN N n) ∧
      parCost N ≤ seqCost N := by sorry

end WangWildeExactCost
