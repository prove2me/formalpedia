-- Prove2me | Theorems.hex_15.hex_d5.Thm_ContractMechDesigner_lemma_C_15_firstBest
-- name    : ContractMechDesigner.lemma_C_15_firstBest
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:22:22.706045+00:00
-- url     : https://prove2.me/theorems/15d5f564-43b2-5c2a-becd-8cb6eb533f0f
-- title:
--   $\Pr[w \ge \delta U_{fb}] \ge (1-F(0))e^{-\delta H_n}$ for MHR $F$ (Lemmas C.15–C.16)
-- statement:
--   Let $F$ be a contribution distribution satisfying Assumption 2.3, with a monotone hazard rate and support bounded above by $r$. Let $U_{fb} = \mathbb{E}_{w\sim F^{\otimes n}}[(w_{\max})^+]$ be the first-best benchmark for $n \ge 1$ i.i.d. agents, and let $H_n = 1 + \frac12 + \cdots + \frac1n$. Then for every $\delta \in [0,1]$,
--
--   $$
--   \Pr_{w\sim F}\big[w \ge \delta\, U_{fb}\big] \;\ge\; (1 - F(0))\, e^{-\delta H_n}.
--   $$
--
--   This is the estimate behind Lemma C.16. There the paper conditions $F$ on $w \ge 0$ to obtain $\bar F$ with $\bar F(z) = (F(z) - F(0))/(1 - F(0))$, bounds $U_{fb} \le \bar\mu_n$ (the expected maximum of $n$ draws from $\bar F$), and applies Lemma C.15 (Giannakopoulos et al., 2021, Lemma 3.3, with $i = n$): $\bar F(\delta\bar\mu_n) \le 1 - e^{-\delta H_n}$. Combined with Lemma C.12 ($k=1$), it yields $U(\alpha) \ge \delta\,(1 - (1 - (1-F(0))e^{-\delta H_n - 1})^n)\, U_{fb}$, which drives Theorem 4.3.
--
--   **Formalization Note.** The statement is evaluated directly at $\delta U_{fb}$ rather than at $\delta\bar\mu_n$, and it uses $\Pr[w \ge \cdot]$ (`survival`). No continuity premise beyond Assumption 2.3 is assumed; an atom at the top of the support is allowed.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.15 (p. 46, PDF 47; Giannakopoulos et al. 2021, Lemma 3.3) and the proof of Lemma C.16, p. 47 (PDF 48)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem lemma_C_15_firstBest (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    (hmhr : IsMHR μ) (r : ℝ) (hr : μ (Ioi r) = 0) (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    (1 - cdf μ 0) * Real.exp (-(δ * (harmonic n : ℝ))) ≤ survival μ (δ * firstBest μ n) := by sorry
end ContractMechDesigner
