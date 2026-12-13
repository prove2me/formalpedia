-- Prove2me | Theorems.hex_18.hex_aa.Thm_LL_KLEndpoint92_table_endpoint_budget
-- name    : LL_KLEndpoint92.table_endpoint_budget
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-13T19:39:52.02096+00:00
-- url     : https://prove2.me/theorems/18aa7710-0c4f-5d09-bcb7-be0614334113
-- title:
--   Zero budget at the least admissible $X$ for every row of Kadiri and Lumley's Table 2
-- statement:
--   For every row of Table 2, with $m,\delta,u=\delta/m,a$ the row's parameters and $X$ its least admissible value, $2.05022\cdot10^{-3}\sqrt X+\tau(\delta,u,X)\nu_m(a+10^{-4})/\int_0^1w_m+u/(2X)<(e^u-1)X(1+\delta/2-\Sigma)$, where $\Sigma$ is the sum over the nontrivial zeros of $\zeta$ in the open critical strip, counted with multiplicity, of $|G(\rho)|X^{\operatorname{Re}\rho-1}$.
-- source:
--   H. Kadiri and A. Lumley, Short effective intervals containing primes, Integers 14 (2014) A61, arXiv:1407.7902, Theorem 2.7, equation 2.64, Table 2

import Mathlib
import Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow
import Definitions.hex_28.hex_e5.Def_LL_KLEndpoint92_evenBase
import Definitions.hex_d0.hex_cf.Def_LL_KLEndpoint92_PrintedRow_threshold
import Definitions.hex_75.hex_fb.Def_LL_KLEndpoint92_PrintedRow_deltaQ
import Definitions.hex_7b.hex_35.Def_LL_KLEndpoint92_PrintedRow_uQ
import Definitions.hex_d6.hex_df.Def_LL_KLEndpoint92_rowEndpointX
import Definitions.hex_34.hex_ed.Def_LL_KLEndpoint92_weight
import Definitions.hex_f1.hex_eb.Def_LL_KLEndpoint92_weightTransform
import Definitions.hex_ad.hex_d8.Def_LL_KLEndpoint92_smoothingG
import Definitions.hex_16.hex_ce.Def_LL_KLEndpoint92_tableTwo
import Definitions.hex_a3.hex_ec.Def_LL_KLEndpoint92_PrintedRow_aQ
import Definitions.hex_99.hex_d3.Def_LL_KLEndpoint92_tailMass
import Definitions.hex_73.hex_7e.Def_LL_KLEndpoint92_tailCoefficient
import Definitions.hex_3f.hex_be.Def_LL_KLEndpoint92_zeroSummand
import Definitions.hex_cd.hex_de.Def_LL_KLEndpoint92_zeroError

open Real Set MeasureTheory

namespace LL_KLEndpoint92
theorem table_endpoint_budget {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by sorry
end LL_KLEndpoint92
