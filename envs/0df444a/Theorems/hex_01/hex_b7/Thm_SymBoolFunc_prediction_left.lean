-- Prove2me | Theorems.hex_01.hex_b7.Thm_SymBoolFunc_prediction_left
-- name    : SymBoolFunc.prediction_left
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:51.468169+00:00
-- url     : https://prove2.me/theorems/01b74b1b-8f32-5b27-aecb-d7330eb31bea
-- title:
--   Lemma 6.1 (Prediction), leftward half for a complex annihilator
-- statement:
--   Let $v:\mathbb Z\to\mathbb C$ be a two-sided sequence and $P_v\in\mathbb C[z]$ a monic polynomial that $v$ satisfies, i.e. $P_v(\mathsf S)v=0$ where $(\mathsf Sv)_k=v_{k+1}$. Let $\eta\ge0$ and assume every root $\lambda$ of $P_v$ has $|\lambda|\ge e^{-\eta}$. Let $A\in\mathbb C[z]$ be divisible by $P_v$, of degree $a\ge1$, with $|A(0)|\ge1$, and let $h\ge1$ satisfy $\|A\|_1\le e^h$, where $\|A\|_1$ is the sum of the moduli of the coefficients. Let $V\in\mathbb R$ and $k_0\in\mathbb Z$ with
--   $$|v_{k_0+i}|\le V\qquad(0\le i<a).$$
--   Then for every integer $b\ge1$,
--   $$|v_{k_0-b}|\;\le\;V\sqrt{ab}\,\exp\bigl(h+\eta b+2\sqrt{2hb}\bigr).$$
--
--   This is the prediction bound (6.1) of Lemma 6.1 on the left of the observed block of $a$ consecutive integers; the bound on the right follows by applying it to $k\mapsto v_{-k}$ and the reversed polynomial. It is used for Propositions 6.6 and 6.7 and in Section 7.
--
--   **Formalization Note.** Compared with Lemma 6.1, the annihilator may be complex: the integrality of $\widehat A$ and $h=\max(1,\log\|\widehat A\|_1)$ are replaced by $|A(0)|\ge1$, $h\ge1$ and $\|A\|_1\le e^h$; $P_v$ need not be the minimal polynomial, and only the lower bound $|\lambda|\ge e^{-\eta}$ on its roots is used.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.1, Lemma 6.1 (lem:recurrence-prediction), left-hand case. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Prediction.lean#L280-L360

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction

namespace SymBoolFunc

open Polynomial Metric Finset
open scoped ComplexConjugate

theorem prediction_left {v : ℤ → ℂ} {Pv : ℂ[X]} (hPm : Pv.Monic)
    (hvP : TwoSidedPolynomialRecurrence v Pv) {η : ℝ}
    (hη : 0 ≤ η) (hroots : ∀ a ∈ Pv.roots, Real.exp (-η) ≤ ‖a‖) (A : ℂ[X]) (hPA : Pv ∣ A)
    (ha : 1 ≤ A.natDegree) (hA0 : 1 ≤ ‖A.coeff 0‖)
    {h : ℝ} (hh : 1 ≤ h) (hAh : coeffL1Norm A ≤ Real.exp h) {V : ℝ} (k₀ : ℤ)
    (hobs : ∀ i : ℕ, i < A.natDegree → ‖v (k₀ + i)‖ ≤ V) (b : ℕ) (hb : 1 ≤ b) :
    ‖v (k₀ - b)‖ ≤ predictionBound V A.natDegree b h η := by sorry

end SymBoolFunc
