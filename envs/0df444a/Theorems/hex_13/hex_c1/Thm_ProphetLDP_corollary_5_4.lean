-- Prove2me | Theorems.hex_13.hex_c1.Thm_ProphetLDP_corollary_5_4
-- name    : ProphetLDP.corollary_5_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:31.461072+00:00
-- url     : https://prove2.me/theorems/13c16066-fe92-55b0-80d1-0364eba527c8
-- title:
--   Corollary 5.4 — phase transition ε = log(γn): lim_n inf W_ε/V = γ/(γ+1)
-- statement:
--   Let $\gamma>0$ and $\varepsilon_n=\log(\gamma n)$. Then
--   $$\lim_{n\to\infty}\ \inf_{X\in\mathcal C_n}\frac{\mathcal W_{\varepsilon_n}(X)}{\mathcal V(X)}=\frac{\gamma}{\gamma+1}.$$
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: ε = log(γn), with n ≥ 1/γ → the limit along all n → ∞ of ratioInf n (W (Real.log (γ * n))) V; reason: n ≥ 1/γ holds for all large n, so the terms with n < 1/γ do not affect the limit
--   - encoding: inf_{X ∈ C_n} W_ε(X)/V(X) → ratioInf n (W ε) V: infimum over InClass F with V F ≠ 0 of the [0, ∞] ratio; reason: the ratio is defined only when V(X) > 0; V(X) = 0 only when every X_i = 0 a.s.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Corollary 5.4, p. 13

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Corollary 5.4** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Corollary 5.4, p. 13, PDF 14).

"Let `γ > 0` and `ε = log(γn)`, with `n ≥ 1/γ`. Then `lim_{n→∞} inf_{X∈C_n} W_ε(X)/V(X) = γ/(γ + 1)`."

**Formalization Note.** The privacy level depends on `n`: `ε_n = log(γ n)`. The limit is along
`n → ∞` in `ℕ`; the side condition `n ≥ 1/γ` (which makes `ε_n ≥ 0`) holds for all large `n`, so the
values at smaller `n` do not affect the limit. `ratioInf` is as in Theorem 5.1. -/
theorem corollary_5_4 (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => ratioInf n (W (Real.log (γ * n))) V) atTop
      (𝓝 (ENNReal.ofReal (γ / (γ + 1)))) := by sorry

end ProphetLDP
