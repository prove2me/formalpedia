-- Prove2me | Theorems.hex_27.hex_49.Thm_DelegUnique_proposition_3_1
-- name    : DelegUnique.proposition_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:22.701484+00:00
-- url     : https://prove2.me/theorems/274969b3-2760-5dd5-aa34-d5221d8809ec
-- title:
--   Proposition 3.1 — a unique IRCP is a strict pure Nash equilibrium
-- statement:
--   For every finite game $G$: if $\mathrm{IRCP}(G) = \{\mu\}$, then $\mu = \delta_{a^*}$ for a pure profile $a^*$ that is a Nash equilibrium and strict, $u_i(a^*) > u_i(a_i, a^*_{-i})$ for all $i$ and $a_i \ne a^*_i$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Proposition 3.1, p. 10

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Proposition 3.1** (arXiv:2602.21470v1, p. 10; proof p. 11). If `IRCP(G) = {μ}`, then `μ` is a
pure Nash equilibrium `δ_{a*}`, and `a*` is strict. -/
theorem proposition_3_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : IRCP u = {μ}) :
    ∃ aStar : ∀ i, A i, μ = pureDist aStar ∧ IsPureNE u aStar ∧ IsStrictNE u aStar := by sorry

end DelegUnique
