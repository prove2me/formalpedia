-- Prove2me | Theorems.hex_20.hex_a4.Thm_WangWildeExactCost_eq_A1
-- name    : WangWildeExactCost.eq_A1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:59.954539+00:00
-- url     : https://prove2.me/theorems/20a4ab4c-61c7-5d9b-8f7b-f4238d014eaa
-- title:
--   Appendix A, Eq. (A1) — $E_\kappa(\rho)=E_\kappa^{\rm dual}(\rho)$ on separable Hilbert spaces
-- statement:
--   For every bipartite state $\rho_{AB}$ acting on a separable Hilbert space,
--   $$E_\kappa(\rho_{AB})=E^{\rm dual}_\kappa(\rho_{AB}),$$
--   with $E_\kappa$ from Definition 1 (Eq. (1)) and $E^{\rm dual}_\kappa$ from Eq. (4).
--
--   Differences from the source:
--   - encoding: a bipartite state on a separable Hilbert space → a density kernel (IsDensity) on α × β with countable α, β; reason: standing convention; same instances
--   - encoding: operator inequalities such as −Q^{T_B} ≤ (J^N)^{T_B} ≤ Q^{T_B} and ‖Tr_B Q‖_∞ for possibly unbounded kernels → positivity of every finite compression (IsPSD, KLE); ‖Tr_B Q‖_∞ as the supremum of ⟨z|Tr_B Q|z⟩ over finitely supported unit vectors z; reason: the paper leaves the infinite-dimensional reading implicit; in finite dimension these are the Loewner order and the operator norm
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: operators V, W in the dual program (4)/(86) → bounded self-adjoint kernels (IsBoundedHerm V, IsBoundedHerm W); reason: Tr ρ(V − W) is the trace pairing of a trace-class with a bounded operator; the dual programs are stated over (bounded) operators
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Appendix A, Eq. (A1), p. 27

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace WangWildeExactCost

/-- **Appendix A, Eq. (A1)** (arXiv:1809.09592v2, p. 27). For every bipartite state `ρ_{AB}` on a
separable Hilbert space, `E_κ(ρ) = E_κ^dual(ρ)`. -/
theorem eq_A1 {α β : Type} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsDensity ρ) :
    kappaState ρ = kappaDualState ρ := by sorry

end WangWildeExactCost
