-- Prove2me | Theorems.hex_3d.hex_d3.Thm_ProperEqExtensive_Sec2_efpe_not_nfPerfect
-- name    : ProperEqExtensive.Sec2.efpe_not_nfPerfect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:32:17.394086+00:00
-- url     : https://prove2.me/theorems/3dd3de8c-635b-597f-98b1-efcc4569a815
-- title:
--   An extensive-form perfect equilibrium that is not normal-form perfect (Remark 2.6)
-- statement:
--   Extensive-form perfection does not imply normal-form perfection. This is part of the point of Remark 2.6, which says that the notion of extensive-form perfect equilibrium (EFPE) is distinct from the normal-form refinements studied in the paper, so the results on normal-form proper equilibria have no implications for EFPE.
--
--   **Claim.** There is a two-player extensive-form game $\Gamma$, given in sequence form, and a profile $x^\star$ such that:
--
--   1. $x^\star$ is an extensive-form perfect equilibrium (Selten 1975, agent-form trembles; see the definition `ProperEqExtensive_EFPE`);
--   2. $x^\star$ is not a normal-form perfect equilibrium point: there is no perfect equilibrium $\pi$ of the represented normal-form game (whose pure strategies are the pure sequence-form strategies) with $x^\star_i=\mathbb E_{s\sim\pi_i}s$ for both players.
--
--   A witness game is the following. Player 1 first chooses $A$ or $B$. After $A$, player 1 moves again and chooses $a$, with payoffs $(1,0)$, or $b$, with payoffs $(0,0)$. After $B$, player 2 chooses $c$, with payoffs $(1,1)$, or $d$, with payoffs $(0,0)$. The profile $x^\star$ has player 1 play $B$ and player 2 play $c$.
--
--   In the normal form, player 1's strategy $Aa$ weakly dominates $B$: it is equally good against $c$ and strictly better against $d$. So $B$ is excluded by normal-form perfection. In the agent form, the root agent compares $A$, whose value $1-\beta$ is diminished by player 1's own later tremble $\beta$ to $b$, with $B$, whose value $1-\delta$ is diminished by player 2's tremble $\delta$ to $d$. Trembles with $\delta\ll\beta$ make $B$ locally optimal.
--
--   **Formalization Note** The game is constructed explicitly in the proof: player 1 has sequences $\varnothing, A, B, Aa, Ab$, and player 2 has sequences $\varnothing, c, d$. NF perfection of a point is expressed through `NFGame.IsPerfectEq` of `Γ.toVGame.toNF` and `VGame.expect`, as for `IsNFProperEqPoint`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Remark 2.6, p. 6 (PDF p. 8): 'A distinct notion of perfect refinement can be defined based on the extensive-form game tree; this is known as the extensive-form perfect equilibrium (EFPE) ... the results of the present paper do not have any implications for EFPE.' EFPE: Selten 1975; NF perfection: Definition 2.5.

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem efpe_not_nfPerfect :
    ∃ (Γ : EFG) (x : Γ.Profile), Γ.IsExtPerfectEq x ∧
      ¬ ∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i := by sorry

end ProperEqExtensive.Sec2
