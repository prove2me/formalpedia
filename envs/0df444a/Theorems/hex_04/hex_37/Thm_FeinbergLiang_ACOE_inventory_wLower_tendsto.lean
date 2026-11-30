-- Prove2me | Theorems.hex_04.hex_37.Thm_FeinbergLiang_ACOE_inventory_wLower_tendsto
-- name    : FeinbergLiang.ACOE.inventory_wLower_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:52.494439+00:00
-- url     : https://prove2.me/theorems/0437d5cf-d78c-52f8-aab6-fe117dc29ce1
-- title:
--   The limit of (1-α)m_α exists and equals w̲ for the inventory problem
-- statement:
--   Let $\alpha_n\uparrow1$ be nonnegative discount factors with $\alpha_1>\alpha^*$. Then $\underline w=\liminf_{\alpha\uparrow1}(1-\alpha)m_\alpha$ is finite and
--
--   $$\lim_{n\to\infty}(1-\alpha_n)m_{\alpha_n}=\underline w.$$
--
--   This is (2.4) (Feinberg et al. 2012, Theorem 4) for the inventory problem.
-- source:
--   Feinberg–Liang 2022, (2.4), p. 572; Feinberg–Kasyanov–Zadoianchuk 2012, Theorem 4 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_wLower_tendsto (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) :
    wLower (inventoryMDP D) ≠ ⊤ ∧
    Tendsto (fun n => ENNReal.ofReal (1 - α n) * mDisc (inventoryMDP D) (α n)) atTop
      (𝓝 (wLower (inventoryMDP D))) := by sorry

end FeinbergLiang.ACOE
