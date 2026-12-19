-- Prove2me | Theorems.hex_42.hex_c6.Thm_ProperEqExtensive_L56_one_player_pe_iff
-- name    : ProperEqExtensive.L56.one_player_pe_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:42:03.04974+00:00
-- url     : https://prove2.me/theorems/42c68b7b-a930-5b5c-9e61-570a1c91c452
-- title:
--   Proper equilibria of one-player games are the strategies supported on value-optimal sequences
-- statement:
--   This gives an explicit description of the normal-form proper equilibria of a one-player extensive-form game, obtained from the sequential characterization of Theorem 4.2.
--
--   Let $\Gamma$ be a one-player extensive-form game in sequence form ($n=1$). Let $X$ be the sequence-form polytope and $u$ the player's utility vector; with one player, $u$ does not depend on the strategy. For a sequence $\sigma$ let
--   $$
--   u^*(\sigma)=\max\{\langle u,y\rangle : y\in X,\ y[\sigma]=1\}
--   $$
--   be the best value achievable while playing $\sigma$ (LP (3)). Then a point $x$ is a normal-form proper equilibrium of $\Gamma$ (in expectation) if and only if
--
--   1. $x\in X$, and
--   2. $x[\sigma]=0$ for every sequence $\sigma$ with $u^*(\sigma)<u^*(\varnothing)$.
--
--   So the proper equilibria of a single-player decision problem are exactly the strategies that never play a sequence from which the optimal value can no longer be reached. In particular they form a face of $X$, and computing one reduces to a single linear program.
--
--   **Formalization Note** `Γ.IsNFProperEqPoint`, `TFDP.ustar` and `EFG.uvec` are from `ProperEqExtensive_Seq`; the root sequence $\varnothing$ is `(Γ.T i).root`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), LP (3) (PDF p. 9), Section 4 sequential properness and Theorem 4.2 (PDF pp. 10-12).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem one_player_pe_iff (Γ : EFG) (hΓ : Γ.n = 1) (x : Γ.Profile) :
    Γ.IsNFProperEqPoint x ↔ ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ σ, (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root → x i σ = 0 := by
  sorry

end ProperEqExtensive.L56
