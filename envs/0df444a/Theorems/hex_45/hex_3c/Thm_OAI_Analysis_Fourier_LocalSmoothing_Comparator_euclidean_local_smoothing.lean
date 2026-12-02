-- Prove2me | Theorems.hex_45.hex_3c.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_euclidean_local_smoothing
-- name    : OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T08:38:04.816163+00:00
-- url     : https://prove2.me/theorems/453cbf7e-a0ad-590f-9b35-53a90f4dc484
-- title:
--   Theorem 1.1 — Euclidean local smoothing
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1** (Euclidean local smoothing). For $n \geq 2$, $2 \leq p < \infty$ and $\varepsilon > 0$, $\|U(T)f\|_{L^p(\mathbb R^n \times I)} \leq C_{n,p,\varepsilon} \|J^{s_+(p)+\varepsilon} f\|_{L^p(\mathbb R^n)}$. At $p = 2$ one can take $\varepsilon = 0$.” Here, as the paper puts it on p. 1: “Write $U(T) = e^{-\mathrm iT|D|}$ for the half-wave propagator, with $|D| = \sqrt{-\Delta}$. Put $I = [1, 2]$, $J = (1 - \Delta)^{1/2}$, and $s_+(p) = \max\left\{0, \frac{n-1}{2} - \frac{n}{p}\right\}$.”
--
--   The statement: for every integer $n \geq 2$ and all real $p, \varepsilon$ with $p \geq 2$ and either $\varepsilon > 0$ or ($p = 2$ and $\varepsilon = 0$), there is $C > 0$ such that every complex-valued Schwartz function $f$ on $\mathbb R^n$ satisfies the following, where $s = \max\{0, (n-1)/2 - n/p\} + \varepsilon$: the function $J^s f$ (`besselPotential s f`) belongs to $L^p(\mathbb R^n)$; the function $(x, t) \mapsto U(t)f(x)$ (`halfWaveIntegral`) belongs to $L^p$ of $\mathbb R^n \times [1,2]$; and
--   $$\|U(\cdot)f\|_{L^p(\mathbb R^n \times [1,2])} \leq C\,\|J^s f\|_{L^p(\mathbb R^n)}.$$
--   The operators are the integral formulas of the bundle `Def_EuclideanLocalSmoothing`.
--
--   *Formalization note.* The estimate is stated for complex Schwartz data $f$ only; the paper says on p. 1: “We state the wave estimates for complex Schwartz data; density gives the indicated extensions, and conjugation gives the other sign of the half wave.” The extensions by density and the other sign of the half wave are not part of this statement. The membership of both functions in $L^p$ is asserted in addition to the inequality.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release preprint, October 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LocalSmoothing.lean (result family 079), Apache License 2.0

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Definitions.hex_3c.hex_9b.Def_EuclideanLocalSmoothing

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications

namespace OAI.Analysis.Fourier.LocalSmoothing.Comparator

theorem euclidean_local_smoothing :
    ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
      ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (besselPotential (max 0 (((n : ℝ) - 1) / 2 - n / p) + ε) f)
          (ENNReal.ofReal p) ∧
        MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ∧
        eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral z.2 f z.1)
          (ENNReal.ofReal p) (observationMeasure n) ≤
        ENNReal.ofReal C *
          eLpNorm (besselPotential (max 0 (((n : ℝ) - 1) / 2 - n / p) + ε) f)
            (ENNReal.ofReal p) volume := by
  sorry

end OAI.Analysis.Fourier.LocalSmoothing.Comparator
