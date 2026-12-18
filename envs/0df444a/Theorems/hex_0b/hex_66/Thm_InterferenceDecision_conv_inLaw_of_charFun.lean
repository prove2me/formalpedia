-- Prove2me | Theorems.hex_0b.hex_66.Thm_InterferenceDecision_conv_inLaw_of_charFun
-- name    : InterferenceDecision.conv_inLaw_of_charFun
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:36.896576+00:00
-- url     : https://prove2.me/theorems/0b6685a3-b5c8-5b30-a04e-b27ba9ea305d
-- title:
--   Lévy continuity theorem for finite laws
-- statement:
--   Let $f_N$ be real statistics on finite outcome spaces with probability weights $w_N$ (nonnegative, summing to one), and let $\mu$ be a probability measure on $\mathbb R$. If for every $t\in\mathbb R$
--
--   $$\sum_\omega w_N(\omega)\,e^{\,i t f_N(\omega)}\;\longrightarrow\;\int e^{itx}\,\mu(dx)\qquad(N\to\infty),$$
--
--   then $f_N\Rightarrow\mu$: for every bounded continuous $h$, $\sum_\omega w_N(\omega)h(f_N(\omega))\to\int h\,d\mu$.
--
--   This is the form of Lévy's continuity theorem used to establish the central limit theorems of the paper on the finite laws of the experiment.
-- source:
--   Lévy continuity theorem (e.g. Billingsley, Probability and Measure, Theorem 26.3); used for (20) of Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Lévy continuity for finite laws: if the characteristic functions `∑_ω w_N(ω) e^{i t f_N(ω)}` of
probability weights converge pointwise to the characteristic function of a probability measure `μ`,
then `f_N ⇒ μ`. -/
theorem conv_inLaw_of_charFun {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (f : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ, Tendsto (fun N => ∑ ω, (w N ω : ℂ) * Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (charFun μ t))) :
    ConvInLaw w f μ := by sorry

end InterferenceDecision
