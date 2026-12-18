-- Prove2me | Theorems.hex_40.hex_f3.Thm_DelegUnique_cce_eq_ce_binary
-- name    : DelegUnique.cce_eq_ce_binary
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:47.115537+00:00
-- url     : https://prove2.me/theorems/40f3e81d-a744-5fb5-9317-1653b41a8379
-- title:
--   Section 4, p. 24 — CCE(G) = CE(G) when every player has two actions
-- statement:
--   For every finite game $G$ (any number of players) in which every player has exactly two actions: $\mathrm{CCE}(G) = \mathrm{CE}(G)$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, p. 24

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

namespace DelegUnique

/-- **CCE = CE with two actions per player** (arXiv:2602.21470v1, Section 4, p. 24). If every player
has exactly two actions, then `CCE(G) = CE(G)`. -/
theorem cce_eq_ce_binary {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (hA : ∀ i, Fintype.card (A i) = 2)
    (u : ι → (∀ i, A i) → ℝ) : CCE u = CE u := by sorry

end DelegUnique
