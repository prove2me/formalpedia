-- Prove2me | Theorems.hex_08.hex_8a.Thm_DelegUnique_matching_pennies_unique_cce
-- name    : DelegUnique.matching_pennies_unique_cce
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:12.039489+00:00
-- url     : https://prove2.me/theorems/088a86b5-20a4-503a-aca5-4a378d06ab79
-- title:
--   Section 4, p. 23 — the mixed Nash equilibrium of a game of matching-pennies type is its unique CCE
-- statement:
--   For every $2 \times 2$ game of matching-pennies type (two players with two actions each, a unique Nash equilibrium, in which both players randomize), the Nash equilibrium is the unique CCE: $\mathrm{NE}(G) = \{\mu\}$ and $\mathrm{CCE}(G) = \{\mu\}$.
--
--   Differences from the source:
--   - encoding: a 2 × 2 game → a game with a two-element player type and two actions per player (part of IsMatchingPenniesType); reason: the same games; the players need not be labelled 1, 2
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, pp. 23–24

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_18.hex_b1.Def_DelegUnique_inducedGame

namespace DelegUnique

/-- **Games of matching-pennies type have a unique CCE** (arXiv:2602.21470v1, Section 4, pp. 23–24).
In a `2 × 2` game of matching-pennies type, the (mixed) Nash equilibrium is the unique CCE. -/
theorem matching_pennies_unique_cce {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    (hu : IsMatchingPenniesType u) :
    ∃ μ : (∀ i, A i) → ℝ, NE u = {μ} ∧ CCE u = {μ} := by sorry

end DelegUnique
