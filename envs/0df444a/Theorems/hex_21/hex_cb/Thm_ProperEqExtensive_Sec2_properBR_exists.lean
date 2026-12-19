-- Prove2me | Theorems.hex_21.hex_cb.Thm_ProperEqExtensive_Sec2_properBR_exists
-- name    : ProperEqExtensive.Sec2.properBR_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:11:12.194378+00:00
-- url     : https://prove2.me/theorems/21cb93c7-3440-5ad1-bf13-29025e3e8284
-- title:
--   Every player has an $\varepsilon$-proper best response (Def. 2.4) for every $\varepsilon>0$
-- statement:
--   Let $G$ be a finite normal-form game, $i$ a player with a nonempty set $S_i$ of pure strategies, $\pi$ a profile of the other players' strategies, and $\varepsilon>0$. Then player $i$ has an $\varepsilon$-proper best response to $\pi_{-i}$ (Definition 2.4). That is, there is a fully mixed $p$ on $S_i$ such that, in the profile $(p,\pi_{-i})$,
--
--   $$u_i(a,\pi_{-i})<u_i(b,\pi_{-i})\ \Longrightarrow\ p(a)\le\varepsilon\,p(b).$$
--
--   The construction uses levels: $p(a)\propto\delta^{\ell(a)}$, where $\ell(a)$ is the number of distinct deviation payoffs strictly above $u_i(a,\pi_{-i})$ and $\delta=\min(\varepsilon,1)$. This is the best-response step in Myerson's existence proof of proper equilibria. Applying it to all players defines the correspondence whose fixed points are $\varepsilon$-proper equilibria.
--
--   **Formalization Note** The profile $(p,\pi_{-i})$ is `Function.update π i p`. Deviation payoffs do not depend on player $i$'s own strategy, which the proof uses.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.4, p. 5 (PDF p. 7); Myerson's existence argument recalled in Section 2.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properBR_exists {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (i : ι) [Nonempty (S i)] (π : ∀ j, S j → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : S i → ℝ, G.IsEpsProperBR ε i (Function.update π i p) := by sorry

end ProperEqExtensive.Sec2
