-- Prove2me | Theorems.hex_07.hex_c7.Thm_LL_KLEndpointBudget_endpoint_budget_numeric_row0
-- name    : LL_KLEndpointBudget.endpoint_budget_numeric_row0
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-23T17:56:16.821028+00:00
-- url     : https://prove2.me/theorems/07c78283-8edb-4aa2-852c-8842f60a4e4e
-- title:
--   Display (2.64) at the endpoint of the Table 2 row $x_0=4\cdot10^{18}$
-- statement:
--   Let $r$ be the row with log index $0$, $m=5$, $\delta=35800\cdot10^{-12}$, height $272519712$, $\sigma=92/100$, $a=2129\cdot10^{-4}$ and $\Delta=36082898$; put $u=\delta/m$, $x_0=4\cdot10^{18}$, $X=x_0/(e^{u}(1+\delta))$, $w_m(t)=(4t(1-t))^m$ and $\nu=\int_0^{a'}w_m+\int_{1-a'}^1 w_m$ with $a'=a+10^{-4}$. Then $2.05022\cdot10^{-3}\sqrt X+T(\delta,u,X)\,\nu\big/\!\int_0^1 w_m+u/(2X)<(e^{u}-1)X\bigl(1+\delta/2-(0.58620+0.02561)\bigr)$, where $T(\delta,u,X)=2(1+\delta)(e^u-1)\frac{\log(e^uX(1+\delta))}{\log(X(e^u-1))}X$.
-- source:
--   Kadiri and Lumley 2014, Short effective intervals containing primes, Integers 14 A61, arXiv:1407.7902v1, page 9 Theorem 2.7 display (2.64) and page 13 Table 2.

import Mathlib
import Definitions.hex_1d.hex_9f.Def_LL_KLEndpointBudget_PrintedRow
import Definitions.hex_4d.hex_ef.Def_LL_KLEndpointBudget_evenBase
import Definitions.hex_23.hex_a5.Def_LL_KLEndpointBudget_PrintedRow_threshold
import Definitions.hex_6f.hex_30.Def_LL_KLEndpointBudget_PrintedRow_deltaQ
import Definitions.hex_0f.hex_4c.Def_LL_KLEndpointBudget_PrintedRow_uQ
import Definitions.hex_3f.hex_5b.Def_LL_KLEndpointBudget_rowEndpointX
import Definitions.hex_d9.hex_9d.Def_LL_KLEndpointBudget_lowZeroBudget
import Definitions.hex_97.hex_8b.Def_LL_KLEndpointBudget_highZeroBudget
import Definitions.hex_a1.hex_50.Def_LL_KLEndpointBudget_PrintedRow_aQ
import Definitions.hex_2a.hex_3d.Def_LL_KLEndpointBudget_weight
import Definitions.hex_8d.hex_25.Def_LL_KLEndpointBudget_tailMass
import Definitions.hex_49.hex_f8.Def_LL_KLEndpointBudget_tailCoefficient

open Real Set MeasureTheory

namespace LL_KLEndpointBudget
theorem endpoint_budget_numeric_row0 (r : PrintedRow) (hr : r = ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowZeroBudget r.logIndex + highZeroBudget r.logIndex)) := by sorry
end LL_KLEndpointBudget
