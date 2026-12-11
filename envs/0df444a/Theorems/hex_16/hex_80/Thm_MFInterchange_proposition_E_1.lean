-- Prove2me | Theorems.hex_16.hex_80.Thm_MFInterchange_proposition_E_1
-- name    : MFInterchange.proposition_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:00.478491+00:00
-- url     : https://prove2.me/theorems/16805505-3004-54e7-ad87-88bde92f6edd
-- title:
--   Proposition E.1 — $\log(d\log d)+1<\beta_{\min}(d)\le(1+\frac1{\log d})\log(1+d\log d)$; $\beta_{\min}(d)=\log d+\log\log d+1+o_d(1)$
-- statement:
--   (a) For every natural $d\ge3$: $\log(d\log d)+1<\beta_{\min}(d)\le\big(1+\frac1{\log d}\big)\log(1+d\log d)$, where $\beta_{\min}(d)=\min_{r>1}\frac{r+d-1}{r-1}\log r$. (b) $\beta_{\min}(d)-(\log d+\log\log d+1)\to0$ as $d\to\infty$ over the natural numbers.
--
--   Differences from the source:
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
--   - encoding: β_min(d) = log d + log log d + 1 + o_d(1) as d → ∞ → Tendsto (d ↦ β_min(d) − (log d + log log d + 1)) atTop (𝓝 0) over ℕ; reason: definition of o_d(1)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition E.1, p. 38

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition E.1** (arXiv:2610.01987v2, p. 38). For `d ≥ 3`,
`log(d log d) + 1 < β_min(d) ≤ (1 + 1/log d) log(1 + d log d)`; consequently
`β_min(d) = log d + log log d + 1 + o_d(1)` as `d → ∞`. -/
theorem proposition_E_1 :
    (∀ d : ℕ, 3 ≤ d →
      Real.log ((d : ℝ) * Real.log d) + 1 < βmin d ∧
      βmin d ≤ (1 + 1 / Real.log d) * Real.log (1 + (d : ℝ) * Real.log d)) ∧
    Tendsto (fun d : ℕ => βmin d - (Real.log d + Real.log (Real.log d) + 1)) atTop (𝓝 0) := by sorry

end MFInterchange
