-- Prove2me | Theorems.hex_41.hex_44.Thm_ChoresWMMS_two_agent_wmms_dichotomy
-- name    : ChoresWMMS.two_agent_wmms_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:13:42.43811+00:00
-- url     : https://prove2.me/theorems/4144c2ed-5158-53d2-8dd5-c32cada98706
-- title:
--   Two agents: WMMS allocations always exist $\iff w_1=w_2$
-- statement:
--   This is the two-agent dichotomy stated in the introduction (p. 4) and in Section 6 (pp. 18–19). An exact WMMS allocation is guaranteed for two agents exactly when their weights are equal.
--
--   Let two agents have weights $w_1\ge w_2>0$. The following are equivalent:
--
--   1. for every finite set of chores and every pair of nonnegative additive cost functions $(v_1,v_2)$, there is a WMMS-fair allocation, i.e. one with $v_i(A_i)\le\mathrm{WMMS}_i$ for $i=1,2$;
--   2. $w_1=w_2$.
--
--   The paper puts it this way: "it is clear that an exact MMS allocation is always possible when the agents have equal weights" (cut-and-choose), and "our findings also show that a WMMS allocation may not exist for any pair of agents with unequal weights, which stands in stark contrast to the symmetric case" (Corollary 1).
--
--   **Formalization Note** The instance has agents `Fin 2` with weights `![w₁, w₂]` and items `Fin m`. The proof combines the platform theorems `ChoresWMMS.cut_and_choose` (equal weights) and `ChoresWMMS.corollary_1` (unequal weights).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 1.1, p. 4: 'it is clear that an exact MMS allocation is always possible when the agents have equal weights ... a WMMS allocation may not exist for any pair of agents with unequal weights, which stands in stark contrast to the symmetric case'; Section 6, p. 18 (cut-and-choose) and Corollary 1, p. 19.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem two_agent_wmms_dichotomy (w₁ w₂ : ℝ) (hw₂ : 0 < w₂) (hw : w₂ ≤ w₁) :
    (∀ (m : ℕ) (v : Fin 2 → Fin m → ℝ), (∀ i e, 0 ≤ v i e) →
      ∃ A : Fin m → Fin 2, IsApproxWMMS (⟨![w₁, w₂], v⟩ : Instance (Fin 2) (Fin m)) 1 A) ↔
    w₁ = w₂ := by sorry

end ChoresWMMS
