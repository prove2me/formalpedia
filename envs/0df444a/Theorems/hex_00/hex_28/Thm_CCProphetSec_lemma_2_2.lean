-- Prove2me | Theorems.hex_00.hex_28.Thm_CCProphetSec_lemma_2_2
-- name    : CCProphetSec.lemma_2_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:58.630488+00:00
-- url     : https://prove2.me/theorems/0028ffca-d5f7-5c26-99e5-1e75edaefa7f
-- title:
--   Lemma 2.2 — p_τ(t, F₁, F₂) ≤ p_τ(t, √(F₁·F₂), √(F₁·F₂))
-- statement:
--   For every measurable threshold function $\tau$, probability laws $F_1,F_2$ on $[0,\infty)$ and $t\in[0,1]$,
--   $$p_\tau(t,F_1,F_2)\ \le\ p_\tau\big(t,\sqrt{F_1\cdot F_2},\sqrt{F_1\cdot F_2}\big),$$
--   where $\sqrt{F_1\cdot F_2}$ is the distribution whose CDF is $x\mapsto\sqrt{F_1(x)F_2(x)}$.
--
--   Differences from the source:
--   - encoding: τ : [0, 1] → ℝ≥0, every threshold function; t unspecified → τ : ℝ → ℝ≥0 measurable; t ∈ [0, 1]; reason: only τ on [0, t] ⊆ [0, 1] is used; p_τ is defined for t ∈ [0, 1]
--   - encoding: √(F₁ · F₂) as a distribution → its CDF x ↦ √(cdfOf (maxLaw ![F₁, F₂]) x), passed to pTau; reason: p_τ depends on a distribution only through its CDF; the paper defines the root law by its CDF (p. 8)
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Lemma 2.2, p. 9

import Mathlib
import Definitions.hex_74.hex_9a.Def_CCProphetSec_pTauFam
import Definitions.hex_9f.hex_b7.Def_CCProphetSec_cdfOf
import Definitions.hex_bc.hex_f5.Def_CCProphetSec_maxLaw

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Lemma 2.2** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Lemma 2.2, p. 9, PDF 9; proof in Appendix B, pp. 20–21).

"For every threshold function `τ : [0, 1] → R≥0`, and distributions `F_1, F_2`, it holds that
`p_τ(t, F_1, F_2) ≤ p_τ(t, √(F_1 · F_2), √(F_1 · F_2))`. (1)"

**Formalization Note.**
* `√(F_1 · F_2)` is the distribution whose CDF is the square root of the CDF of `F_1 · F_2`
  (p. 8, "`ⁿ√D` as the distribution with a CDF equal to the `n`-th root of the CDF of `D`"); `p_τ`
  depends on it only through that CDF, `x ↦ √(cdfOf (maxLaw ![F₁, F₂]) x)`.
* `t ∈ [0, 1]`; `τ` any measurable function. -/
theorem lemma_2_2 (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (F₁ F₂ : Measure ℝ≥0)
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTauFam τ t ![cdfOf F₁, cdfOf F₂] ≤
      pTauFam τ t ![fun x => Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) x),
        fun x => Real.sqrt (cdfOf (maxLaw ![F₁, F₂]) x)] := by sorry

end CCProphetSec
