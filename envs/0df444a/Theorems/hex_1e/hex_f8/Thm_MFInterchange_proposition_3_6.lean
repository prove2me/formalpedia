-- Prove2me | Theorems.hex_1e.hex_f8.Thm_MFInterchange_proposition_3_6
-- name    : MFInterchange.proposition_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:01.318783+00:00
-- url     : https://prove2.me/theorems/1ef84fa3-e7f3-55be-8170-44774adb7e61
-- title:
--   Proposition 3.6 — $\beta_{\min}(d)=\log d+\log\log d+1+o_d(1)$ and $\beta_{\min}(d)<\beta_c(d)<d$
-- statement:
--   (a) $\beta_{\min}(d)-(\log d+\log\log d+1)\to0$ as $d\to\infty$ over the natural numbers, $\beta_{\min}(d)=\min_{r>1}\frac{r+d-1}{r-1}\log r$; (b) for every natural $d\ge3$: $\beta_{\min}(d)<\beta_c(d)$ and $\beta_c(d)<d$, where $\beta_c(d)=\frac{2(d-1)}{d-2}\log(d-1)$.
--
--   Differences from the source:
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
--   - encoding: o_d(1) → Tendsto … atTop (𝓝 0) over ℕ; reason: definition of o_d(1)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition 3.6, p. 16

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition 3.6** (arXiv:2610.01987v2, p. 16). `β_min(d) = log d + log log d + 1 + o_d(1)`,
and `β_min(d) < β_c(d) < d` for every `d ≥ 3`. -/
theorem proposition_3_6 :
    Tendsto (fun d : ℕ => βmin d - (Real.log d + Real.log (Real.log d) + 1)) atTop (𝓝 0) ∧
    ∀ d : ℕ, 3 ≤ d → βmin d < βc d ∧ βc d < d := by sorry

end MFInterchange
