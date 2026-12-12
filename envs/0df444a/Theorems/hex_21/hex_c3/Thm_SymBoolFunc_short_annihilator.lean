-- Prove2me | Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
-- name    : SymBoolFunc.short_annihilator
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.999207+00:00
-- url     : https://prove2.me/theorems/21c3f7c2-f7f7-5e58-b8c8-05209fc06fae
-- title:
--   Lemma 5.1 (Short integer annihilator)
-- statement:
--   Let $y=(y_k)_{k\in\mathbb Z}$ be a two-sided rational sequence whose minimal polynomial $P\in\mathbb Q[z]$ (monic, satisfied by $y$, and dividing every polynomial satisfied by $y$) has degree $d\ge1$. Suppose that for some $b\in\mathbb Z$,
--   $$y_{b+i}\in\{-1,1\}\qquad(0\le i<3d-1).$$
--   Then there is a polynomial $A\in\mathbb Z[z]$ such that
--   $$P\mid A\ \text{in }\mathbb Q[z],\qquad\deg A<2d,\qquad A(0)\ne0,\qquad\|A\|_1\le8d^2,$$
--   where $\|A\|_1$ is the sum of the absolute values of the coefficients of $A$.
--
--   Applied to the signs on the agreement interval, this gives the fixed short integer annihilator $A$ of (5.1), which is the source of all arithmetic in the proof: it makes the defect integral (Corollary 5.2), controls the angular distribution of the roots (Proposition 5.8), and enters the endpoint test.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.1, Lemma 5.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L43-L172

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem short_annihilator {y : ℤ → ℚ} {P : ℚ[X]} (hP : IsMinimalPolynomial y P)
    (hd : 1 ≤ P.natDegree) (b : ℤ)
    (hsign : ∀ i : ℕ, i < 3 * P.natDegree - 1 → y (b + i) = 1 ∨ y (b + i) = -1) :
    ∃ A : ℤ[X], P ∣ A.map (Int.castRingHom ℚ) ∧ A.natDegree < 2 * P.natDegree ∧
      A.coeff 0 ≠ 0 ∧ coeffL1Norm (A.map (Int.castRingHom ℂ)) ≤ 8 * (P.natDegree : ℝ) ^ 2 := by sorry

end SymBoolFunc
