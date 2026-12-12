-- Prove2me | Theorems.hex_48.hex_c0.Thm_SymBoolFunc_root_count_arith
-- name    : SymBoolFunc.root_count_arith
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:11.10869+00:00
-- url     : https://prove2.me/theorems/48c08fec-56d1-5ec2-acf8-75983db33d16
-- title:
--   Step 5 of Lemma 8.1: the final numerical inequality
-- statement:
--   Let $n,K,N_s$ be natural numbers and $M,\ell,\Lambda,\tau,\alpha,\alpha_2,\theta,\eta,\sigma,\kappa,w,N_d,D_0,H_0,C_F,C_E,C_K,C_d$ real numbers satisfying:
--   1. $n>0$, $\tau>0$, $16\tau\le\alpha_2\le1/16$, $\alpha_2-4\tau\le\alpha\le\alpha_2$, $0<\theta\le\alpha_2-8\tau$;
--   2. $8\tau\le\sigma\le4w\tau$, $w\ge1$, $\Lambda\ge1$;
--   3. $K\le C_KM\ell/(\Lambda w)$, $N_s\le D_0$, $64D_0\log(\alpha_2/\tau)\le n\tau\alpha_2$;
--   4. $N_d\,\eta\le C_d\,M^2\ell\tau$, $H_0\le C_EM\ell$, $1/n\le\kappa$;
--   5. $e^{\ell}=n+3$, $\ell\ge1$, $M\ge1$, $M\tau\ge1$;
--   6. $C_F,C_E,C_K,C_d\ge0$;
--   7. $16\Lambda M^2\ell\le n\alpha_2$ and $4.5C_K+C_d+C_F+C_E+5\le\Lambda$.
--
--   Then
--   $$(2\cos(\alpha/2))^n\cdot2\Bigl(\frac{8\sigma}\tau\Bigr)^K\Bigl(\frac{5\alpha_2}{\tau/128}\Bigr)^{N_s}e^{N_d\eta}\bigl(2\cos(\theta/2)\bigr)^{-n}\cdot\Bigl(e^{n\tau^2/2+C_FM^2\ell\tau}+3(n+1)\frac{e^{H_0}}{\kappa}\Bigr)\le e^{-n\tau\alpha_2/4}.$$
--
--   This is Step 5 of the proof of Lemma 8.1: the bound on the inner component obtained in Steps 1–4 is at most $e^{-n\tau\alpha_2/4}$, which then feeds Corollary 5.3 with $\epsilon=e^{-n\tau\alpha_2/4}$.
--
--   **Formalization Note.** This is a purely real-variable inequality; the variable $\Lambda$ (named `Λs` in the Lean statement) is instantiated with $\Lambda=R/\ell$, and $C_K,C_E,C_d$ with the constants of Proposition 6.7 and Theorem 4.1.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Step 5 of the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountCore.lean#L372-L471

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
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem root_count_arith {n K Ns : ℕ} {M ℓ Λs τ α α₂ θ η σ κ w Nd D₀ H₀ CF CE CK CDeg : ℝ}
    (hn : 0 < n) (hτ : 0 < τ) (h16 : 16 * τ ≤ α₂) (hα₂1 : α₂ ≤ 1 / 16)
    (hα₁ : α₂ - 4 * τ ≤ α) (hαα : α ≤ α₂) (hθ0 : 0 < θ) (hθα : θ ≤ α₂ - 8 * τ)
    (hσ8 : 8 * τ ≤ σ) (hσw : σ ≤ 4 * w * τ) (hw : 1 ≤ w)
    (hΛ1 : 1 ≤ Λs) (hK : (K : ℝ) ≤ CK * M * ℓ / (Λs * w)) (hNs : (Ns : ℝ) ≤ D₀)
    (hCL : 64 * D₀ * Real.log (α₂ / τ) ≤ n * τ * α₂) (hNdη : Nd * η ≤ CDeg * (M ^ 2 * ℓ * τ))
    (hH₀ : H₀ ≤ CE * M * ℓ) (hκ : 1 / n ≤ κ) (hℓ : Real.exp ℓ = n + 3) (hℓ1 : 1 ≤ ℓ)
    (hM1 : 1 ≤ M) (hMτ : 1 ≤ M * τ) (hCF : 0 ≤ CF) (hCE : 0 ≤ CE) (hCK : 0 ≤ CK)
    (hCD : 0 ≤ CDeg) (hscale : 16 * Λs * M ^ 2 * ℓ ≤ n * α₂)
    (hΛC : 4.5 * CK + CDeg + CF + CE + 5 ≤ Λs) :
    (2 * Real.cos (α / 2)) ^ n *
        (2 * ((8 * σ / τ) ^ K * (5 * α₂ / (τ / 128)) ^ Ns) *
          (Real.exp (Nd * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹)) *
        (Real.exp (n * τ ^ 2 / 2 + CF * M ^ 2 * ℓ * τ) + 3 * (n + 1) * (Real.exp H₀ / κ)) ≤
      Real.exp (-(n * τ * α₂ / 4)) := by sorry

end SymBoolFunc
