-- Prove2me | Theorems.hex_01.hex_be.Thm_IncoherentPurity_Adaptive_Supplement_klDiv_compProd_le_lintegral
-- name    : IncoherentPurity.Adaptive.Supplement.klDiv_compProd_le_lintegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:19.269585+00:00
-- url     : https://prove2.me/theorems/01bee0e5-6fb7-5d2a-ad80-75d0f22561e8
-- title:
--   Conditional KL divergence is at most the average pointwise KL
-- statement:
--   **Conditional KL divergence is at most the average pointwise KL divergence.**
--
--   Let $\lambda$ be a finite measure on a measurable space $X$, and let $\kappa,\eta$ be Markov kernels from $X$ to a measurable space $Y$. Then
--   $$D\bigl(\lambda\otimes\kappa\,\big\|\,\lambda\otimes\eta\bigr)\le\int_XD\bigl(\kappa(x)\,\|\,\eta(x)\bigr)\,d\lambda(x),$$
--   where the right-hand side is a (lower) Lebesgue integral of extended nonnegative values. No countability assumption is placed on $X$ or $Y$.
--
--   This is the inequality behind the additivity of KL divergence for conditionally independent observations. In the proof of Proposition 5.4 it bounds the information in a non-adaptive transcript by the sum of single-copy informations.
--
--   **Formalization Note.** Mathlib's equality version of this chain rule assumes countably generated spaces; only the inequality is needed here, and it holds in general.
-- source:
--   Optimal purity estimation with incoherent measurements (pinned source), proof of Proposition 5.4, Eqs. (5.13)-(5.16), PDF p.17; cf. Mathlib InformationTheory.KullbackLeibler.ChainRule (TODO for general spaces)

import Mathlib.InformationTheory.KullbackLeibler.ChainRule

open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive.Supplement

/-- Conditional KL inequality used for "additivity of KL-divergence for product distributions"
in the proof of Proposition 5.4, (5.14)–(5.15), PDF p.17: for a finite measure `λ` and Markov
kernels `κ, η`, the KL divergence between the joint laws `λ ⊗ κ` and `λ ⊗ η` is at most the
`λ`-average of the pointwise KL divergences. No countability assumption on the spaces; the
average is the (lower) Lebesgue integral. -/
theorem klDiv_compProd_le_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (lam : Measure X) [IsFiniteMeasure lam] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    InformationTheory.klDiv (lam ⊗ₘ κ) (lam ⊗ₘ η) ≤
      ∫⁻ x, InformationTheory.klDiv (κ x) (η x) ∂lam := by sorry

end IncoherentPurity.Adaptive.Supplement
