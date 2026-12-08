-- Prove2me | Theorems.hex_15.hex_08.Thm_WangWildeExactCost_proposition_22
-- name    : WangWildeExactCost.proposition_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:23.123942+00:00
-- url     : https://prove2.me/theorems/15086df9-6862-5026-8383-af96790d527f
-- title:
--   Proposition 22 — $Q_\Theta(N)\le E_\kappa(N)$
-- statement:
--   For every quantum channel $N_{A\to B}$, $Q_\Theta(N_{A\to B})\le E_\kappa(N_{A\to B})$, where $Q_\Theta(N)=\log_2\|T_B\circ N\|_\diamond$ is the partial transposition bound (Eq. (214)).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B (finite or infinite dimensional) and a quantum channel N_{A→B} → countable index types A, B with operators as kernels on ℓ²(A), ℓ²(B); N a map on kernels that is linear, completely positive and trace preserving on trace-class kernels (published IsTraceClassChannel); reason: standing convention of Sec. III (p. 7); every separable Hilbert space has a countable orthonormal basis; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: ‖T_B ∘ N‖_⋄ (completely bounded trace norm) → the supremum of ‖(id_R ⊗ T_B ∘ N)(ρ_RA)‖₁ over separable R and states ρ_RA; reason: the diamond norm of a Hermiticity-preserving map is attained on states (pure states); this is also the form the proof uses (218)-(219), and in infinite dimension it is the natural definition
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 22, p. 21

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Proposition 22** (arXiv:1809.09592v2, p. 21, Eq. (215)). For every channel `N_{A→B}`,
`Q_Θ(N) ≤ E_κ(N)`. -/
theorem proposition_22 {A B : Type} [Countable A] [Countable B] (N : Op A → Op B) (hN : IsTraceClassChannel N) :
    QTheta N ≤ kappaChannel N := by sorry

end WangWildeExactCost
