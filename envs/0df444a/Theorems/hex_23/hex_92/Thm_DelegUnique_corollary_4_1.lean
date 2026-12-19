-- Prove2me | Theorems.hex_23.hex_92.Thm_DelegUnique_corollary_4_1
-- name    : DelegUnique.corollary_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:36.29792+00:00
-- url     : https://prove2.me/theorems/2392dcb1-4372-5043-8de6-ca2a6b9bd230
-- title:
--   Corollary 4.1 — the set of games with a unique pure CCE is open
-- statement:
--   For fixed finite players and action sets, the set of games $u \in \mathbb R^{A \times N}$ for which $\mathrm{CCE}(A, u) = \{\delta_{a^*}\}$ for some profile $a^*$ is open. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
--   - encoding: the space of games ℝ^{A×N} → ι → (∀ i, A i) → ℝ with the product topology; reason: the same Euclidean space with coordinates indexed by players and profiles
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Corollary 4.1, p. 19

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

namespace DelegUnique

/-- **Corollary 4.1** (arXiv:2602.21470v1, p. 19). For fixed finite players and action sets, the set
of games `u ∈ ℝ^{A × N}` with a unique CCE that is pure is open. -/
theorem corollary_4_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i)) :
    IsOpen {u : ι → (∀ i, A i) → ℝ | ∃ aStar : ∀ i, A i, CCE u = {pureDist aStar}} := by sorry

end DelegUnique
