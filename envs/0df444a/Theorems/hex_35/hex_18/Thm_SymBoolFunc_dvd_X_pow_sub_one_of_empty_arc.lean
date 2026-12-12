-- Prove2me | Theorems.hex_35.hex_18.Thm_SymBoolFunc_dvd_X_pow_sub_one_of_empty_arc
-- name    : SymBoolFunc.dvd_X_pow_sub_one_of_empty_arc
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:11.323086+00:00
-- url     : https://prove2.me/theorems/3518f729-ec6f-5c9f-a284-c95c166b7a3a
-- title:
--   A cyclotomic $P$ with no root within angle $1/384$ of $-1$ divides $(z^{Q_0}-1)^{\deg P}$
-- statement:
--   Let $P\in\mathbb Q[z]$, $Q\in\mathbb Z[z]$ and $Q_0\in\mathbb N$ such that
--   1. every integer $1\le q\le4825$ divides $Q_0$;
--   2. $Q$ maps to $P$ under $\mathbb Z[z]\to\mathbb Q[z]$;
--   3. $Q$ is a finite product (with multiplicity) of cyclotomic polynomials $\Phi_q$ with $q\ge1$;
--   4. every complex root $z$ of $P$ has angle $|\arg(-z)|>1/384$.
--
--   Then
--   $$P\ \big|\ \bigl(z^{Q_0}-1\bigr)^{\deg P}\quad\text{in }\mathbb Q[z].$$
--
--   In Section 10.2 ("Bounded period") this shows that, once Lemma 8.1 has emptied the arc of angle $1/384$ around $-1$, every cyclotomic factor of $P$ has order below $4826$, so the recurrence $y$ is annihilated by a power of $z^{Q_0}-1$ with $Q_0$ a multiple of $\operatorname{lcm}(1,\dots,4825)$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 10.2, "Bounded period" step of the long-agreement case. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/PeriodicAgreement.lean#L256-L319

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
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

namespace SymBoolFunc

open Filter Polynomial Finset

theorem dvd_X_pow_sub_one_of_empty_arc {P : ℚ[X]} {Q : ℤ[X]} {Q₀ : ℕ}
    (hQ₀ : ∀ q : ℕ, 1 ≤ q → q ≤ 4825 → q ∣ Q₀)
    (hQP : Q.map (Int.castRingHom ℚ) = P) (hcyc : IsCyclotomicProduct Q)
    (hempty : ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots, 1 / 384 < rootAngle z) :
    P ∣ (X ^ Q₀ - 1) ^ P.natDegree := by sorry

end SymBoolFunc
