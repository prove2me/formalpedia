-- Prove2me | Theorems.hex_2d.hex_01.Thm_FoundationsML_ModelSelection_excess_error_le_l1_distance_to_regression_function
-- name    : FoundationsML.ModelSelection.excess_error_le_l1_distance_to_regression_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:46.513665+00:00
-- url     : https://prove2.me/theorems/2d012a4c-9ea2-425b-8b00-101a794995dd
-- title:
--   Plug-in bound: $R(h)-R^*\le\mathbb E|h-(2\eta-1)|$
-- statement:
--   The excess error of a scoring function is at most its $L^1$ distance to the regression function.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability. Let $h:\mathcal X\to\mathbb R$ be a measurable, integrable scoring function. Write $R(h)$ for the classification error of $\operatorname{sgn}h$, with the convention $\operatorname{sgn}0=+1$, and $R^*$ for the Bayes error. Then
--   $$R(h)-R^*\le\mathbb E_{x\sim D_{\mathcal X}}\Big[\big|h(x)-(2\eta(x)-1)\big|\Big].$$
--
--   The function $2\eta-1=\mathbb E[y\mid x]$ is the regression function of the label $y\in\{-1,+1\}$, and its sign is the Bayes classifier. The bound says that any estimate $h$ of the regression function yields a plug-in classifier whose excess error is controlled by the estimation error in $L^1$. It is the plug-in counterpart of Theorem 4.7. By Cauchy–Schwarz and `square_loss_excess_risk_regression_identity`, it gives $R(h)-R^*\le(\mathcal L_{\mathrm{sq}}(h)-\mathcal L_{\mathrm{sq}}^*)^{1/2}$ for the square loss.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Lemma 4.5 (p. 75) and Section 4.7; cf. Devroye, Gyorfi, Lugosi, A Probabilistic Theory of Pattern Recognition, Springer 1996, Theorem 2.2

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Plug-in bound from Lemma 4.5 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Lemma 4.5, p. 75; cf. Devroye, Györfi & Lugosi 1996, Theorem 2.2): the
excess error of the sign of any integrable measurable score `h` is at most its `L¹` distance to
the regression function `2η − 1`: `R(h) − R* ≤ E|h − (2η − 1)|`. -/
theorem excess_error_le_l1_distance_to_regression_function {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) (hh_int : Integrable h DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      ∫ x, |h x - (2 * η x - 1)| ∂DX := by sorry

end FoundationsML.ModelSelection
