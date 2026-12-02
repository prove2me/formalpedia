-- Prove2me | Theorems.hex_26.hex_46.Thm_DoubleMoralHazard_Baseline_tenureContract_measurable
-- name    : DoubleMoralHazard.Baseline.tenureContract_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:50:10.027667+00:00
-- url     : https://prove2.me/theorems/26468b25-0f61-5db3-b1e0-8a56a306b872
-- title:
--   Tenure-and-termination contracts are measurable contracts
-- statement:
--   Let $\gamma = \gamma(w;\bar w, j^u, j^o)$ be the tenure-and-termination contract with tenure threshold $\bar w$, jumps $j^u$ (reported $u$-arrivals) and $j^o$ ($o$-arrivals) and initial promised utility $w$: the promised utility drifts by $dW_t=r(W_t-\bar w)\,dt$ between observed events, jumps to $\min\{W_{t-}+j,\bar w\}$ at an observed event (paying the excess $(W_{t-}+j-\bar w)^+$), and the contract terminates when $W$ first reaches $0$.
--
--   For every measurable effort-and-reporting strategy $\sigma$ of the agent, the realized termination time
--   $$\omega\mapsto\tau(\omega)$$
--   and the realized cumulative payment path
--   $$(\omega,t)\mapsto L_t(\omega)$$
--   are measurable, the latter jointly in the sample point and time. Hence $\gamma$ is a measurable contract in the sense of the contract space $\Gamma$ (p. 11).
--
--   This is the measurability half of the membership $\gamma^i(w)\in\Gamma$ for the contracts of Definitions 1–3.
-- source:
--   Tian, Astashkina and Duenyas, Dynamic Contract Design in the Presence of Double Moral Hazard, SSRN 4249177 (preprint), p. 21, Theorem 1 (membership γⁱ(wⁱ) ∈ Γ^IC), with Definitions 1–3, pp. 15–17, and the contract space Γ, limited liability and (IC), pp. 11–12

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts

namespace DoubleMoralHazard.Baseline
theorem tenureContract_measurable (P : Params) (wbar ju jo w : ℝ) :
    IsMeasurableContract P (tenureContract P wbar ju jo w) := by sorry
end DoubleMoralHazard.Baseline
