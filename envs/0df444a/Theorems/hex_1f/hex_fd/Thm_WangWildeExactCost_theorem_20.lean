-- Prove2me | Theorems.hex_1f.hex_fd.Thm_WangWildeExactCost_theorem_20
-- name    : WangWildeExactCost.theorem_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:22.50029+00:00
-- url     : https://prove2.me/theorems/1ffd77a7-b417-5d40-8cbc-b4d7254f8897
-- title:
--   Theorem 20 — $E_{\rm PPT}(N)\le E_{\rm PPT}(\omega)=E_\kappa(\omega)$ for PPT-simulable channels
-- statement:
--   Let $N_{A\to B}$ be a PPT-simulable channel with associated resource state $\omega_{A'B'}$ (Definition 4). Then the exact sequential PPT simulation cost is bounded as
--   $$E_{\rm PPT}(N_{A\to B})\le E_{\rm PPT}(\omega_{A'B'})=E_\kappa(\omega_{A'B'}),$$
--   with $E_{\rm PPT}(\omega)$ the exact PPT entanglement cost of the state (Eq. (21)).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: (n, M) sequential code with the last channel's memories A_nB_n trivial and exactness (156)-(160) / (162) → SeqCode with arbitrary final memories traced out; exactness IsExactSeq in the matrix-element form (156)-(160); reason: the paper notes the final memories can be taken trivial without loss of generality (p. 15): appending a partial trace (completely-PPT-preserving) maps one form to the other with the same M; (156) is the paper's definition and (162) is its stated equivalent
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Theorem 20, p. 20

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Theorem 20** (arXiv:1809.09592v2, p. 20, Eq. (199)). If `N_{A→B}` is PPT-simulable with resource
state `ω_{A'B'}`, then `E_PPT(N) ≤ E_PPT(ω) = E_κ(ω)`. -/
theorem theorem_20 {A B A' B' : Type} [Countable A] [Countable B] [Countable A'] [Countable B']
    (N : Op A → Op B) (hN : IsTraceClassChannel N) (ω : Op (A' × B'))
    (hsim : IsPPTSimulable N ω) :
    seqCost N ≤ stateCost ω ∧ stateCost ω = kappaState ω := by sorry

end WangWildeExactCost
