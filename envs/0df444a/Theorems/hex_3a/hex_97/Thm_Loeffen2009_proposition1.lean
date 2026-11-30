-- Prove2me | Theorems.hex_3a.hex_97.Thm_Loeffen2009_proposition1
-- name    : Loeffen2009.proposition1
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:54:57.1173+00:00
-- url     : https://prove2.me/theorems/3a970a45-4d3e-40d9-a38b-8f9d118a3f1c
-- title:
--   Proposition 1: shape of the scale derivative
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Suppose the Lévy measure has a nonnegative log-convex density $\pi$ of the negative jump magnitudes, allowing the identically zero density. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. Then $a^*$ is the greatest minimiser. The scale function is continuously differentiable on $(0,\infty)$ and, if $X$ has unbounded variation, $W'$ is Lipschitz on every positive compact interval. There exists $a'\in[0,a^*]$ such that $W'$ is strictly decreasing on $(0,a')$, equals the minimum on positive points of $[a',a^*)$, and is strictly increasing and strictly convex on $(a^*,\infty)$.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 5–6. Includes the sufficient smoothness recalled immediately before Lemma 6.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.proposition1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hlc : Loeffen2009.logConvexDensity X π) :
    IsGreatest (Loeffen2009.scaleMinimisers W) (Loeffen2009.aStar W) ∧
      Loeffen2009.sufficientlySmooth X W ∧
      ∃ a : ℝ, Loeffen2009.derivativeShape W a := by sorry
