-- Prove2me | Theorems.hex_42.hex_1a.Thm_ProperEqExtensive_Sec2_nash_closed
-- name    : ProperEqExtensive.Sec2.nash_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:32:41.509866+00:00
-- url     : https://prove2.me/theorems/421aa089-658b-572e-ba51-107b966c1448
-- title:
--   The set of Nash equilibria is closed
-- statement:
--   Let $G$ be a finite normal-form game. The set of Nash equilibria (Definition 2.2) is closed: if every $\pi^{(k)}$ is a Nash equilibrium and $\pi^{(k)}\to\pi^\ast$, then $\pi^\ast$ is a Nash equilibrium. That is, $\pi^\ast$ is a mixed profile and for every player $i$ and pure strategy $a\in S_i$,
--
--   $$u_i(a,\pi^\ast_{-i})\le u_i(\pi^\ast).$$
--
--   Together with the closedness of the sets of perfect and proper equilibria, this shows that all three solution concepts in the refinement chain proper $\subseteq$ perfect $\subseteq$ Nash recalled in Section 2 are closed subsets of the strategy space.
--
--   **Formalization Note** The notion is `NFGame.IsNash`. Expected and deviation utilities are polynomial, hence continuous, in the profile.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.2, p. 4-5 (PDF pp. 6-7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem nash_closed {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsNash (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsNash πs := by sorry

end ProperEqExtensive.Sec2
