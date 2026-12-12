-- Prove2me | Theorems.hex_43.hex_1b.Thm_SymBoolFunc_far_end_sum_bound
-- name    : SymBoolFunc.far_end_sum_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:16.373428+00:00
-- url     : https://prove2.me/theorems/431b5f5d-114d-5504-8aa7-f09f6b9a0342
-- title:
--   Summing test coefficients against the defects beyond an index $n_b\ge t$
-- statement:
--   Let $n,t,n_b$ be integers with $t\ge1$, $2t<n$ and $t\le n_b$, and put $q_t=t/(n-t)$. Let $P=\sum_kP_kz^k$ be a complex polynomial, $E:\mathbb Z\to\mathbb C$ a sequence, and $\Phi\ge0$ such that $|P(z)|\le(1+q_t^{-1})^n\Phi$ for every $z$ with $|z|=1/q_t$. Then
--   $$\Bigl|\sum_{k=n_b+1}^{n}P_kE_k\Bigr|\le(n+1)\binom nt\,\Phi\Bigl(\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|+\sum_{t<k<n-t}q_t^{\,k-(n-t)}|E_k|\Bigr).$$
--
--   The two sums on the right are the second and third weighted defect sums of (6.9). In Step 4 of Theorem 9.2 this is applied with $n_b=\bar n$ and $P=\mathcal S_{f_A}$ (Cauchy's estimate on $|z|=1/q_t$ combined with (7.4)); it is also used with $n_b=t$ in the root count of Lemma 8.1.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 4 of the proof of Theorem 9.2; also used in the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTools.lean#L766-L823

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
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector

namespace SymBoolFunc

open Polynomial Finset Metric

theorem far_end_sum_bound {n t nb : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n) (htnb : t ≤ nb)
    {P : ℂ[X]} {E : ℤ → ℂ} {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hP : ∀ z : ℂ, ‖z‖ = ((t : ℝ) / (n - t))⁻¹ →
      ‖P.eval z‖ ≤ (1 + ((t : ℝ) / (n - t))⁻¹) ^ n * Φ) :
    ‖∑ k ∈ Ico (nb + 1) (n + 1), P.coeff k * E k‖ ≤ (n + 1) * n.choose t * Φ *
      (∑ k ∈ Icc (n - t) n, ((t : ℝ) / (n - t)) ^ (k - (n - t)) * ‖E k‖ +
        ∑ k ∈ Ioo t (n - t), ((t : ℝ) / (n - t))⁻¹ ^ (n - t - k) * ‖E k‖) := by sorry

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc
