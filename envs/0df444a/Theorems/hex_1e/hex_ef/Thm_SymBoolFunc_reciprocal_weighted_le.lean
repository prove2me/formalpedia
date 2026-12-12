-- Prove2me | Theorems.hex_1e.hex_ef.Thm_SymBoolFunc_reciprocal_weighted_le
-- name    : SymBoolFunc.reciprocal_weighted_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.443838+00:00
-- url     : https://prove2.me/theorems/1eef1268-592e-5167-875c-3398c9543b32
-- title:
--   Weighted $\ell^1$ bound for the reciprocal of a polynomial close to $1$
-- statement:
--   Let $\Theta\in\mathbb C[z]$ with $\Theta(0)=1$, and let $\Theta^{-1}=\sum_{j\ge0}[z^j]\Theta^{-1}\,z^j$ be its inverse as a formal power series. Let $W\ge0$ and $\varepsilon<1$ be real numbers such that
--   $$\sum_{j=1}^{\deg\Theta}\bigl|[z^j]\Theta\bigr|\,W^j\;\le\;\varepsilon .$$
--   Then the series $\sum_{j\ge0}|[z^j]\Theta^{-1}|\,W^j$ converges and
--   $$\sum_{j\ge0}\bigl|[z^j]\Theta^{-1}\bigr|\,W^j\;\le\;\frac1{1-\varepsilon}.$$
--
--   This is the weighted $\ell^1$ (geometric series) step at the end of the proof of Lemma 6.5 (Completion): with $W=q^{-1/4}$ and $\varepsilon=\epsilon_N\le1/8$ it gives $\sum_j|[z^j]\Theta^{-1}|q^{-j/4}\le8/7$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, last step of the proof of Lemma 6.5 (Completion); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ModelSpace.lean#L738-L827

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem reciprocal_weighted_le (Θ : ℂ[X]) (hΘ0 : Θ.coeff 0 = 1) {W ε : ℝ} (hW : 0 ≤ W)
    (hε : ε < 1) (hsum : ∑ j ∈ Icc 1 Θ.natDegree, ‖Θ.coeff j‖ * W ^ j ≤ ε) :
    Summable (fun j ↦ ‖rationalCoeff 1 Θ j‖ * W ^ j) ∧
      ∑' j, ‖rationalCoeff 1 Θ j‖ * W ^ j ≤ 1 / (1 - ε) := by sorry

end SymBoolFunc
