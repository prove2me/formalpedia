-- Prove2me | Theorems.hex_11.hex_4e.Thm_ScreeningTollsDamages_Gen_toll_feasible
-- name    : ScreeningTollsDamages.Gen.toll_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:47.082416+00:00
-- url     : https://prove2.me/theorems/114ec46e-4a5d-5cee-a24c-24f2e0ca2169
-- title:
--   Market-clearing toll mechanisms are feasible
-- statement:
--   Let $\mu$ be a measure on $\mathbb R^2$ and let $(c_A^*,c_B^*)$ be market-clearing tolls for supplies $s_A,s_B$ on the square $T=[0,L]^2$: they are non-negative and the toll mechanism $\{(A,1,c_A^*),(B,1,c_B^*)\}$ allocates exactly $s_A$ and $s_B$. Then this toll mechanism is feasible (well formed, (IC), (IR) and (S)), and every type $(a,b)$ obtains
--   $$u_{(a,b)}(a,b)=\max\{(a-c_A^*)_+,\,(b-c_B^*)_+\}.$$
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Section 5 (p. 12, toll-only mechanisms) and p. 14 (market-clearing tolls)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem toll_feasible {L : ℝ} (μ : Measure (ℝ × ℝ)) (sA sB cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare L) μ sA sB cA cB) :
    (tollMech cA cB).Feasible (typeSquare L) μ sA sB ∧
    ∀ q : ℝ × ℝ, (tollMech cA cB).util q q = max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by sorry

end Gen
end ScreeningTollsDamages
