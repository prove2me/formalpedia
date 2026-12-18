-- Prove2me | Theorems.hex_18.hex_0f.Thm_DelegUnique_corollary_4_2
-- name    : DelegUnique.corollary_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:02.149622+00:00
-- url     : https://prove2.me/theorems/180f2dfa-3cdb-5b91-a1d7-9f79718eafbe
-- title:
--   Corollary 4.2 — in a symmetric game a unique CCE is a pure Nash equilibrium
-- statement:
--   For every finite symmetric game $G$ (common action set $S$ with $|S| \ge 2$; $u_{\sigma(i)}(a_{\sigma^{-1}(1)}, \dots, a_{\sigma^{-1}(n)}) = u_i(a)$ for every permutation $\sigma$): if $\mathrm{CCE}(G) = \{\mu\}$ then $\mu = \delta_{a^*}$ for a pure Nash equilibrium $a^*$.
--
--   Differences from the source:
--   - reading: 'symmetric' (not defined in the paper) → common action set S and u_{σ(i)}(a ∘ σ⁻¹) = u_i(a) for every permutation σ (IsSymmetric); reason: the standard n-player definition
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Corollary 4.2, p. 24

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Corollary 4.2** (arXiv:2602.21470v1, p. 24). If `G` is symmetric and `CCE(G) = {μ}`, then `μ`
is a pure Nash equilibrium. -/
theorem corollary_4_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [Fintype S]
    [DecidableEq S] (hS : 2 ≤ Fintype.card S) (u : ι → (ι → S) → ℝ) (hsym : IsSymmetric u)
    (μ : (ι → S) → ℝ) (hμ : CCE (A := fun _ => S) u = {μ}) :
    ∃ aStar : ι → S, μ = pureDist (A := fun _ => S) aStar ∧ IsPureNE u aStar := by sorry

end DelegUnique
