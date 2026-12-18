-- Prove2me | Theorems.hex_16.hex_1c.Thm_MoriSovereignty_theorem_1_sovereignty_iff_self_regarding_utilitarian
-- name    : MoriSovereignty.theorem_1_sovereignty_iff_self_regarding_utilitarian
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:33.326382+00:00
-- url     : https://prove2.me/theorems/161cf370-9902-504a-8ac3-bb2e687bde53
-- title:
--   Theorem 1 — under mutual independence, sovereignty $\iff$ $u_0$ is a positive linear combination of the self-regarding utilities
-- statement:
--   Let $I$ be a finite set of individuals, each $X_i$ with at least two outcomes, $X = \prod_i X_i$. Let $\succsim_0$ and every $\succsim_i$ be vNM-rational on $\Delta(X)$ with bounded utility indices $u_0$, $u_i$, and suppose each $\succsim_i$ satisfies mutual independence of $X_i$ and $X_{-i}$. Then for any subutility indices with $u_i(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})$ for all $i$ and $x$: $\succsim_0$ satisfies individual sovereignty if and only if there are $c \in \mathbb R$ and $a_i > 0$ with $u_0(x) = c + \sum_i a_i u_{i,i}(x_i)$ for all $x \in X$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: lotteries Δ(X) (resp. Δ(Y)): probability distributions with finite support; ∫u dP the finite sum (footnote 2) → Lottery Ω: a PMF with finite support; Lottery.expect u P = Σ_{ω ∈ supp P} P(ω) u(ω); marginals are PMF pushforwards; reason: the same objects and the same expected utility
--   - encoding: ≿_i, ≿_0 vNM-rational with (bounded) utility indices u_i, u_0 → relations on lotteries given together with bounded indices u_i, u_0 (IsVNMIndex: bounded and EU-representing); reason: this is the paper's vNM-rationality with the index named, as the paper names it
--   - encoding: u_0 is a positive linear combination of {u_{i,i}} → ∃ c ∈ ℝ, a_i > 0 with u_0(x) = c + Σ_i a_i u_{i,i}(x_i); reason: u_0 is unique only up to positive affine maps and every proof drops the constant ('The c can be dropped', pp. 24, 31)
--   - reading: {u_{i,i}}: the self-regarding utilities of decompositions u_i = u_{i,i} + u_{i,-i} → the equivalence is stated for every family of decompositions u_i x = u_{i,i}(x_i) + u_{i,-i}(x_{-i}); reason: decompositions exist by mutual independence (Fishburn 1965/1967, Proposition 5) and the paper's claim does not depend on the choice
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Theorem 1, p. 7

import Mathlib
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty

namespace MoriSovereignty

/-- **Theorem 1** (arXiv:2606.25904v2, Theorem 1, p. 7). Suppose each `≿_i` satisfies mutual
independence of `X_i` and `X_{-i}`. `≿_0` satisfies individual sovereignty if and only if `u_0` is a
positive linear combination of `{u_{i,i}}_{i ∈ I}`.

**Formalization Note** Individuals are a finite type `ι`, each `X i` has at least two elements
(standing assumption, p. 5), and `X = ∀ i, X i`. Every preference is a relation on finitely
supported lotteries with a bounded vNM index (`IsVNMIndex`): `u_i` for `≿_i`, `u_0` for `≿_0`. The
self-regarding utilities are any additive decompositions `u_i = u_{i,i} + u_{i,-i}` (which exist by
mutual independence, Fishburn 1965); the equivalence is stated for every such choice. "Positive
linear combination" carries the additive constant `c` that the paper drops (p. 24). -/
theorem theorem_1_sovereignty_iff_self_regarding_utilitarian {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Nontrivial (X i)]
    (r0 : Pref (∀ j, X j)) (u0 : (∀ j, X j) → ℝ) (h0 : IsVNMIndex r0 u0)
    (r : ι → Pref (∀ j, X j)) (u : ι → (∀ j, X j) → ℝ) (hr : ∀ i, IsVNMIndex (r i) (u i))
    (hMI : ∀ i, MutualIndep (r i) i)
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecomp (u i) i (uii i) (uio i)) :
    Sovereign r0 r ↔ IsPosLinComb u0 uii := by sorry

end MoriSovereignty
