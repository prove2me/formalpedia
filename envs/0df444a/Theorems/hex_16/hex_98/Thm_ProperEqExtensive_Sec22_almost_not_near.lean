-- Prove2me | Theorems.hex_16.hex_98.Thm_ProperEqExtensive_Sec22_almost_not_near
-- name    : ProperEqExtensive.Sec22.almost_not_near
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:45:41.936975+00:00
-- url     : https://prove2.me/theorems/16985b4b-160d-5fc9-94dc-05b4862a5ef2
-- title:
--   $\delta$-almost Nash equilibria need not be $\delta$-near
-- statement:
--   Almost equilibria need not be near equilibria (Remark 2.10).
--
--   For every $\delta\in(0,1)$ there is a finite normal-form game $G$, in fact a one-player game with two pure strategies, and a mixed profile $\pi$ such that:
--   1. $\pi$ is a $\delta$-almost Nash equilibrium: no player gains more than $\delta$ by deviating to any pure strategy,
--   $$u_i(a,\pi_{-i})\le u_i(\pi)+\delta\qquad\text{for all } i \text{ and all pure } a;$$
--   2. $\pi$ is not $\delta$-near any Nash equilibrium: for every Nash equilibrium $\pi^*$ of $G$,
--   $$\|\pi-\pi^*\|_2>\delta .$$
--
--   Remark 2.10 of the source distinguishes $\delta$-almost equilibria, where every player is $\delta$-almost best responding, from $\delta$-near equilibria, which lie within distance $\delta$ of an exact equilibrium. The source explains that only the "near" notion can be transferred to perfect and proper equilibria, and adopts it throughout, e.g. in the problems of Theorem 5.7. This theorem shows that the two notions differ already for Nash equilibria.
--
--   **Formalization Note** Games are `NFGame`, with mixed profiles `IsMixedProfile`, expected utilities `expUtil` and `devUtil`, and Nash equilibria `IsNash` (platform definition `ProperEqExtensive_Game`). The distance is the Euclidean norm over all (player, strategy) coordinates. In the proof, $G$ pays $\delta$ for the first strategy and $0$ for the second, and $\pi$ plays the second strategy.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Remark 2.10 (Almost vs. near equilibria), Section 2.2.2, p. 7 (PDF p. 9).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec22

open ProperEqExtensive NFGame

theorem almost_not_near (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (G : NFGame (Fin 1) (fun _ => Fin 2)) (π : ∀ _ : Fin 1, Fin 2 → ℝ),
      IsMixedProfile π ∧ (∀ i a, G.devUtil i a π ≤ G.expUtil i π + δ) ∧
      ∀ πs, G.IsNash πs → δ < Real.sqrt (∑ i, ∑ a, (π i a - πs i a) ^ 2) := by sorry

end ProperEqExtensive.Sec22
