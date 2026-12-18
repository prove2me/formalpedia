-- Prove2me | Theorems.hex_2e.hex_98.Thm_ScreeningTollsDamages_Gen_efficiency
-- name    : ScreeningTollsDamages.Gen.efficiency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:47.34194+00:00
-- url     : https://prove2.me/theorems/2e98328f-ed32-5983-836c-48a3b4c3e023
-- title:
--   Market-clearing tolls maximize allocative efficiency
-- statement:
--   Let $\mu$ be a finite measure concentrated on $T=[0,L]^2$ and let $(c_A^*,c_B^*)$ be market-clearing tolls for supplies $s_A,s_B$. For every feasible mechanism $M=(c,x,y)$,
--   $$\int \big[u_{(a,b)}(a,b)+c(a,b)\big]\,d\mu \;\le\; \int \big[u^*_{(a,b)}(a,b)+c^*(a,b)\big]\,d\mu,$$
--   where $u^*,c^*$ are the utility and the toll paid under the market-clearing toll mechanism (tolls are paid by participants only). Since $u+c = x\cdot v$ for a participant receiving a good of value $v$, the left side is the allocative efficiency (6) of $M$.
--
--   This is the competitive-equilibrium efficiency step in the proof of Lemma 1, here stated for all feasible mechanisms (damaged ones included).
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 1 proof, Appendix C.3 (pp. 39-40), and Section 6 (p. 27)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem efficiency {L : ℝ} (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (hT : μ (typeSquare L)ᶜ = 0)
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) μ sA sB cA cB)
    (M : Mechanism) (hM : M.Feasible (typeSquare L) μ sA sB) :
    ∫ q, (M.util q q + M.paid q) ∂μ ≤ ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ := by sorry

end Gen
end ScreeningTollsDamages
