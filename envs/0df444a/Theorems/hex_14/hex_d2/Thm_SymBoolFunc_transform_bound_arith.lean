-- Prove2me | Theorems.hex_14.hex_d2.Thm_SymBoolFunc_transform_bound_arith
-- name    : SymBoolFunc.transform_bound_arith
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:37.846511+00:00
-- url     : https://prove2.me/theorems/14d205ba-75d5-54ac-abb5-c30c7355a0cf
-- title:
--   Arithmetic inequality behind the local bound (9.4) on $H_\psi$
-- statement:
--   Let $M\ge1$ be an integer and let $u,n,g,\varrho,X$ be real numbers with
--   $$u\ge1,\quad 0\le g\le1,\quad \varrho=\frac{M}{4\bigl(\tfrac{17}{2}u+M+1\bigr)},\quad X\le17u,\quad M(n+1)\le2u^2,\quad n\ge0 .$$
--   Then
--   $$\frac{(\varrho+g)^M}{\varrho^M}\,\exp\Bigl(\bigl(\tfrac X2+1\bigr)\varrho+5(n+1)\varrho^2\Bigr)\;\le\;\Bigl(24\Bigl(1+\frac{g\cdot\frac{17}{2}u}{M}\Bigr)\Bigr)^{M}.$$
--
--   This is the numerical part of the derivation of the local bound (9.4) for the transform $H_\psi$ of the endpoint test: with $V_0=8.5u$ and the Cauchy radius $\varrho=m/(4(V_0+m+1))$ (here $M$ plays the role of $m$ and $X$ of $|x-u|$), it turns the Cauchy estimate into $|H_\psi(x)|\le(24(1+gV_0/m))^m$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2, derivation of the local norm bound (9.4); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTest.lean#L284-L340

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest

namespace SymBoolFunc

open Polynomial Finset Metric

theorem transform_bound_arith {M : ℕ} (hM : 1 ≤ M) {u n g ϱ X : ℝ} (hu : 1 ≤ u) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hϱ : ϱ = M / (4 * (17 / 2 * u + M + 1))) (hX : X ≤ 17 * u)
    (hmn : (M : ℝ) * (n + 1) ≤ 2 * u ^ 2) (hn : 0 ≤ n) :
    (ϱ + g) ^ M * Real.exp ((X / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2) / ϱ ^ M ≤
      (24 * (1 + g * (17 / 2 * u) / M)) ^ M := by sorry

end SymBoolFunc
