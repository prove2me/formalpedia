-- Prove2me | Theorems.hex_08.hex_0e.Thm_ProphetLDP_theorem_6_3
-- name    : ProphetLDP.theorem_6_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:13.255913+00:00
-- url     : https://prove2.me/theorems/080e39a1-7264-509f-b283-32169d654644
-- title:
--   Theorem 6.3 — tight ratio of the LDP online optimum against the LDP prophet: C_{ε,n} = (1+e^{−ε})/2 (corrected: n ≥ 2, ratio 1 at n = 1)
-- statement:
--   Let $\varepsilon\ge0$ and $C_{\varepsilon,n}=\inf_{X\in\mathcal C_n}\mathcal W_\varepsilon(X)/\mathcal L_\varepsilon(X)$, where $\mathcal W_\varepsilon$ is the optimal $\varepsilon$-LDP online stopping value (7) and $\mathcal L_\varepsilon$ the optimal $\varepsilon$-LDP private-prophet value (20). Then
--   $$C_{\varepsilon,n}=\frac{1+e^{-\varepsilon}}{2}=:C_\varepsilon\quad\text{for every }n\ge2,\qquad C_{\varepsilon,1}=1.$$
--   In particular $\mathcal W_\varepsilon(X)\ge C_\varepsilon\mathcal L_\varepsilon(X)$ for every instance, and the constant is tight for every $n\ge2$.
--
--   Differences from the source:
--   - correction: C_{ε,n} = (1 + e^{−ε})/2 for all n ∈ N* → for every n ≥ 2; and C_{ε,1} = 1; reason: the paper's own proof (PDF 30): 'When n = 1, the competitive ratio is W_ε(X_1)/L_ε(X_1) = E[X_1]/E[X_1] = 1', so C_{ε,1} = 1 ≠ (1 + e^{−ε})/2 for ε > 0. Excluded case: n = 1, stated separately with its true value
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: inf_{X ∈ C_n} W_ε(X)/Lε ε(X) → ratioInf n (W ε) Lε ε: infimum over InClass F with Lε ε F ≠ 0 of the [0, ∞] ratio; reason: the ratio is defined only when Lε ε(X) > 0; Lε ε(X) = 0 only when every X_i = 0 a.s.
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Theorem 6.3, p. 17

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Theorem 6.3** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Theorem 6.3, p. 17, PDF 18), corrected at `n = 1`.

"In this section, we compute the value of the following worst-case competitive ratio,
`C_{ε,n} := inf_{X∈C_n} W_ε(X)/L_ε(X)`." "For `ε ≥ 0`, and for all `n ∈ N*`, it holds that
`C_{ε,n} = (1 + e^{−ε})/2 := C_ε` (21)."

**Formalization Note.**
* `ratioInf n (W ε) (Lε ε)` is `C_{ε,n}`: the infimum over `X ∈ C_n` (independent, non-negative,
  finite means) with `L_ε(X) ≠ 0` of `W_ε(X)/L_ε(X)`; `L_ε(X) = 0` only when every `X_i = 0` a.s.
* Correction at `n = 1`: the paper prints "for all `n ∈ N*`", but for one variable both the online
  agent and the prophet earn `E[X_1]` (the paper's own proof, PDF 30: "When `n = 1`, the competitive
  ratio is `W_ε(X_1)/L_ε(X_1) = E[X_1]/E[X_1] = 1`"), so `C_{ε,1} = 1 ≠ (1 + e^{−ε})/2` for `ε > 0`. The
  theorem states `C_{ε,n} = (1 + e^{−ε})/2` for every `n ≥ 2` and `C_{ε,1} = 1`. In particular
  `W_ε(X) ≥ C_ε L_ε(X)` for every `n ≥ 1` and every instance. -/
theorem theorem_6_3 (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ n : ℕ, 2 ≤ n → ratioInf n (W ε) (Lε ε) = ENNReal.ofReal ((1 + Real.exp (-ε)) / 2)) ∧
      ratioInf 1 (W ε) (Lε ε) = 1 := by sorry

end ProphetLDP
