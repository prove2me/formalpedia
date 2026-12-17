-- Prove2me | Theorems.hex_0f.hex_95.Thm_CCProphetSec_theorem_C_1_lower
-- name    : CCProphetSec.theorem_C_1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:00.513397+00:00
-- url     : https://prove2.me/theorems/0f95f6d0-7a07-5975-b9af-d5f710012d21
-- title:
--   Theorem C.1 (lower bound): activation-based algorithms need $\Omega(\ln(1/\varepsilon)/\ln\ln(1/\varepsilon))$ copies
-- statement:
--   This is the lower half of Theorem C.1: activation-based algorithms need $\Omega\bigl(\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)\bigr)$ copies.
--
--   There are constants $c>0$ and $\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ and every number of copies $k\ge1$ with
--   $$k<c\,\frac{\ln(1/\varepsilon)}{\ln\ln(1/\varepsilon)},$$
--   there is an instance $F_1,\dots,F_n$ (laws on $[0,\infty)$) on which every activation-based algorithm $\mathrm{ALG}$ on $k$ copies of each reward satisfies $\mathbb E[\mathrm{ALG}]<(1-\varepsilon)\,\mathbb E[\mathrm{OPT}]$. An activation-based algorithm activates reward $e=(i,j)$ with value $v$ arriving at time $t$ with probability $g_e(v,t)$, independently through the reward's uniform mark, and selects the first activated reward.
--
--   Together with the upper bound inherited from the blind algorithm of Lemma 4.1, this gives $\Theta\bigl(\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)\bigr)$ for this class.
--
--   **Formalization Note.** `Achieves IsActivation ε k` says that on every instance some activation-based rule on `k` copies reaches `(1 − ε)·E[OPT]`; the statement asserts that this fails for every `k ≥ 1` below `c · ln(1/ε)/ln ln(1/ε)`.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, https://arxiv.org/abs/2411.10892, Appendix C, Theorem C.1 (lower bound part), pp. 21-22

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_0b.hex_55.Def_CCProphetSec_IsActivation

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Theorem C.1, lower bound** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Theorem C.1, pp. 21–22, PDF 21–22): activation-based algorithms need `Ω(ln(1/ε)/ln ln(1/ε))` copies. -/
theorem theorem_C_1_lower :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) →
        ¬ Achieves IsActivation ε k := by sorry

end CCProphetSec
