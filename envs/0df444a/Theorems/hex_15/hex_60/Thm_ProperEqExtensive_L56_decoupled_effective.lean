-- Prove2me | Theorems.hex_15.hex_60.Thm_ProperEqExtensive_L56_decoupled_effective
-- name    : ProperEqExtensive.L56.decoupled_effective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:00:18.500905+00:00
-- url     : https://prove2.me/theorems/1560441b-7d8c-5471-b55c-6e01eea45230
-- title:
--   Effective Lemma 5.6 for decoupled games (any number of players)
-- statement:
--   This is the effective form of Lemma 5.6, the form used for FIXP$_a$ membership in Theorem 5.7(1), for **decoupled** extensive-form games. It extends the one-player case to any number of players.
--
--   Call an extensive-form game $\Gamma$ in sequence form *decoupled* if every player's utility vector $u_i$ does not depend on the strategies of the opponents. In that case $u_i(x)$ is the same vector for all profiles $x$, so the game is a family of independent decision problems; every one-player game is decoupled. Let $\delta>0$ be rational and $L=|\langle\Gamma\rangle\langle\delta\rangle|$.
--
--   **Claim.** There is a constant $k$ such that, for every decoupled $\Gamma$, every $\delta$, and every $\epsilon$ with
--   $$
--   0<\epsilon\le 2^{-2^{L^k+k}},
--   $$
--   the following holds: every $\epsilon$-sequentially proper equilibrium $x$ of $\Gamma$ in the sense of LP (4) is within Euclidean distance $\delta/2$ of a normal-form proper equilibrium of $\Gamma$.
--
--   Behind this is a linear rate. Prune each player's strategy to the actions that keep the optimal value $u_i^*$; this moves $x$ by at most $d^3\epsilon$, where $d$ is the total number of sequences, and yields a proper equilibrium. In general games, Lemma 5.6 needs quantifier elimination because the opponents' trembles move the values $u_i^*$.
--
--   **Formalization Note** Decoupledness is the hypothesis `∀ i x y, Γ.uvec i x = Γ.uvec i y`. The other predicates are those of `ProperEqExtensive_Seq`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17), LP (3)-(4) (PDF pp. 9-10), Theorem 4.2 (PDF p. 12), proof of Theorem 5.7(1) (PDF p. 18).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem decoupled_effective : ∃ k : ℕ, ∀ (Γ : EFG), (∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) →
    ∀ (δ : ℚ), 0 < δ → ∀ ε : ℝ, 0 < ε →
    ε ≤ (1 / 2 : ℝ) ^ (2 ^ ((Γ.enc ++ encRat δ).length ^ k + k)) →
    ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x →
      ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ / 2 := by sorry

end ProperEqExtensive.L56
