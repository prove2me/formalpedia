-- Prove2me | Theorems.hex_2c.hex_4d.Thm_ChenCapacityTerminals_Exact_MassMark_postorder_marks_bound
-- name    : ChenCapacityTerminals.Exact.MassMark.postorder_marks_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:21.427131+00:00
-- url     : https://prove2.me/theorems/2c4d1644-51df-519d-be65-cb1a9162a83b
-- title:
--   Section 2.3: postorder marking gives $\le W/(t+1)$ marks and retained mass $\le t$
-- statement:
--   This is the weighted-separation count of Section 2.3.
--
--   Let $T$ be a mass tree with total integer mass $W$ (definition `CCT_MassMark`), and run postorder marking with threshold $t$. Let $k$ be the number of marks and $\rho$ the mass retained at the root. Then
--   $$\rho\le t\qquad\text{and}\qquad k\,(t+1)+\rho\le W .$$
--   In particular $k\le W/(t+1)$.
--
--   In the paper, "each mark removes a disjoint portion of integer mass at least $t+1$, so there are at most $W/(t+1)$ marks. Every component after removal of the marks has mass at most $t$: its highest surviving vertex retained precisely that mass when it was processed." The second inequality is the mark count. The first, applied at every subtree, is the component bound. This gives the term $W/(t+1)$ in the probe count of Theorem 2.1.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, 'Weighted separation and implementation': 'Each mark removes a disjoint portion of integer mass at least t + 1, so there are at most W/(t + 1) marks. Every component after removal of the marks has mass at most t'.

import Definitions.hex_3c.hex_40.Def_CCT_MassMark

namespace ChenCapacityTerminals.Exact.MassMark

theorem postorder_marks_bound (t : ℕ) (T : MTree) :
    (T.mark t).1 ≤ t ∧ (T.mark t).2 * (t + 1) + (T.mark t).1 ≤ T.mass := by sorry

end ChenCapacityTerminals.Exact.MassMark
