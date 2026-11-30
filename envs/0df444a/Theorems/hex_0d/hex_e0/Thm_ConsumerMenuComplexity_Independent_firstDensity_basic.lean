-- Prove2me | Theorems.hex_0d.hex_e0.Thm_ConsumerMenuComplexity_Independent_firstDensity_basic
-- name    : ConsumerMenuComplexity.Independent.firstDensity_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:23.964706+00:00
-- url     : https://prove2.me/theorems/0de01d97-ba03-557a-a2aa-1208fe68ea1e
-- title:
--   Density (19): normalization, positivity, finite means
-- statement:
--   Let $\tilde f(v)=e^{-v}\sqrt{(v+2)/v}$ for $0<v\le2$, $\tilde f(v)=\sqrt2\,e^{-v}$ for $v>2$, and $\tilde f(v)=0$ for $v\le0$. Then:
--
--   1. $\tilde f$ is Lebesgue integrable and $\int_{\mathbb R}\tilde f>0$;
--   2. $f_1=C\tilde f$ with $C=(\int\tilde f)^{-1}$ is a probability density supported on $(0,\infty)$;
--   3. the law $D_1$ with density $f_1$ and the uniform law $U(0,1)$ are probability measures on $[0,\infty)$;
--   4. both laws have finite mean;
--   5. $f_1(v)>0$ for every $v>0$.
--
--   These are the normalization and integrability facts behind the construction of the hard instance: the singularity $\tilde f(v)\sim\sqrt{2/v}$ at $0$ is integrable.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, Appendix B.1, density (19) and 'Checking the conditions', PDF p.34 (printed p.33)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- Density (19), PDF p.33: integrability, normalization, positivity and finite means. -/
theorem firstDensity_basic :
    Integrable rawDensity ∧ 0 < (∫ v : ℝ, rawDensity v) ∧ IsDensity firstDensity ∧
    IsProbabilityMeasure firstLaw ∧ IsProbabilityMeasure uniformLaw ∧
    Integrable (fun v : ℝ≥0 => (v : ℝ)) firstLaw ∧
    Integrable (fun v : ℝ≥0 => (v : ℝ)) uniformLaw ∧
    (∀ v : ℝ, 0 < v → 0 < firstDensity v) := by sorry

end ConsumerMenuComplexity.Independent
