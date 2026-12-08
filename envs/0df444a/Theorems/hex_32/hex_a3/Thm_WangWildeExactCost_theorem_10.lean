-- Prove2me | Theorems.hex_32.hex_a3.Thm_WangWildeExactCost_theorem_10
-- name    : WangWildeExactCost.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:50.652663+00:00
-- url     : https://prove2.me/theorems/32a366f3-72cb-5437-8cf0-5997a52fda02
-- title:
--   Theorem 10 (Monotonicity) — $E_\kappa(M)\ge E_\kappa(\Theta_{\rm PPT}(M))$ for PPT superchannels (52)
-- statement:
--   Let $M_{\hat A\to\hat B}$ be a quantum channel and $\Theta_{\rm PPT}$ a completely-PPT-preserving superchannel of the form (52), $\Theta_{\rm PPT}(M)=P^{\rm post}_{A_M\hat BB_M\to B}\circ M_{\hat A\to\hat B}\circ P^{\rm pre}_{A\to\hat AA_MB_M}$ with completely-PPT-preserving channels $P^{\rm pre}$ (Alice $A$ → Alice $\hat AA_M$, Bob $B_M$) and $P^{\rm post}$ (Alice $A_M$, Bob $\hat BB_M$ → Bob $B$), $M$ acting tensored with the identity on the memories $A_M,B_M$ (arbitrary separable systems). Then
--   $$E_\kappa(M_{\hat A\to\hat B})\ \ge\ E_\kappa(\Theta_{\rm PPT}(M_{\hat A\to\hat B})).$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
--   - encoding: the trivial Bob input of P^pre and trivial Alice output of P^post → a Unit factor in the bipartite index types; reason: a one-dimensional system; same instances
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Theorem 10 (Monotonicity), p. 9

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Theorem 10 (Monotonicity)** (arXiv:1809.09592v2, p. 9, Eq. (75)). For every channel `M_{Â→B̂}`
and every completely-PPT-preserving superchannel `Θ_PPT` of the form (52), with completely-PPT-
preserving `P^pre_{A→ÂA_MB_M}` and `P^post_{A_MB̂B_M→B}` and arbitrary separable memories `A_M`
(Alice), `B_M` (Bob): `E_κ(M) ≥ E_κ(Θ_PPT(M))`. -/
theorem theorem_10 {A B Ahat Bhat AM BM : Type} [Countable A] [Countable B] [Countable Ahat]
    [Countable Bhat] [Countable AM] [Countable BM]
    (M : Op Ahat → Op Bhat) (hM : IsTraceClassChannel M)
    (Ppre : Op (A × Unit) → Op ((Ahat × AM) × BM)) (hpre : IsCPPTChannel Ppre)
    (Ppost : Op (AM × (Bhat × BM)) → Op (Unit × B)) (hpost : IsCPPTChannel Ppost) :
    kappaChannel (superchannel Ppre M Ppost) ≤ kappaChannel M := by sorry

end WangWildeExactCost
