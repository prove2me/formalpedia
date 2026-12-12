-- Prove2me | Theorems.hex_10.hex_ad.Thm_SymBoolFunc_rnm_arith
-- name    : SymBoolFunc.rnm_arith
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:24.228866+00:00
-- url     : https://prove2.me/theorems/10ad4857-cf71-544d-9b1f-1294a1c0d921
-- title:
--   Arithmetic for the proof of Lemma 8.2 (Roots near $-1$)
-- statement:
--   Let $M,\ell,\Lambda',n,r,C_A,C_B,C_T,C_H,C_L,c_1,C_q,N_D,N_\alpha,T,\alpha_2$ be real numbers, and put
--   $$\tau=\frac{N_D}{36\,C_AM^2\ell}.$$
--   Assume:
--   1. $M\ge2$, $\ell\ge1$, and $C_A,C_B,C_H,C_L,c_1>0$;
--   2. $C_q\ge600(C_B+1)$ and $C_q\ge36C_A$;
--   3. $\Lambda'\ge C_q+3$, $\Lambda'\ge8C_T/c_1+1$, $\Lambda'\ge32C_T/(c_1C_q)$, $\Lambda'\ge2592\,C_LC_A^2/C_q$, $\Lambda'\ge600\,C_HC_A^2/C_q^3$;
--   4. $C_qM\ell\le N_D<C_qM\ell+1$, $0\le N_\alpha<N_D$, and $N_D\le C_AM^2\ell\,\alpha_2+2C_BM\ell$;
--   5. $M^3\Lambda'\ell\le n$, $0\le T\le C_T\ell/(c_1\Lambda')$, and $r=\Lambda'\ell M$.
--
--   Then
--   1. $1/M\le\tau$;
--   2. $16\tau\le\alpha_2$;
--   3. $N_\alpha+8T/\tau<r$;
--   4. $C_L\,(N_\alpha+8T/\tau)\log(\alpha_2/\tau)\le n\tau\alpha_2$;
--   5. $$\frac{4C_HM^2\ell^2}{n\tau\alpha_2}+\frac{8T}{\tau}<N_D-\bigl(C_AM^2\ell\cdot16\tau+2C_BM\ell\bigr).$$
--
--   In the proof of Lemma 8.2, $N_D=\lceil C_qM\ell\rceil$, $\alpha_2$ is the $N_D$-th smallest root angle, $N_\alpha=N_{\rm all}(\alpha_2)$, $\Lambda'=\Lambda$, and $C_A,C_B,C_T$ are the constants of Proposition 5.8: conclusions 1–4 verify the hypotheses (8.1) of Lemma 8.1, and conclusion 5 gives the contradiction with the count of roots of angle at most $\alpha_2-16\tau$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.2, arithmetic in the proof of Lemma 8.2. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCount.lean#L517-L623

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

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem rnm_arith {M ℓ Λ' n r CA CB CT CH CL c₁ Cq ND Nα T α₂ : ℝ} (hM : 2 ≤ M) (hℓ : 1 ≤ ℓ)
    (hCA : 0 < CA) (hCB : 0 < CB) (hCH : 0 < CH) (hCL : 0 < CL) (hc₁ : 0 < c₁)
    (hCq1 : 600 * (CB + 1) ≤ Cq) (hCq2 : 36 * CA ≤ Cq)
    (hΛ1 : Cq + 3 ≤ Λ') (hΛ2 : 8 * CT / c₁ + 1 ≤ Λ') (hΛ3 : 32 * CT / (c₁ * Cq) ≤ Λ')
    (hΛ4 : 2592 * CL * CA ^ 2 / Cq ≤ Λ') (hΛ5 : 600 * CH * CA ^ 2 / Cq ^ 3 ≤ Λ')
    (hND1 : Cq * M * ℓ ≤ ND) (hND2 : ND < Cq * M * ℓ + 1) (hNα0 : 0 ≤ Nα) (hNα : Nα < ND)
    (hα₂ : ND ≤ CA * M ^ 2 * ℓ * α₂ + 2 * (CB * M * ℓ)) (hn : M ^ 3 * (Λ' * ℓ) ≤ n)
    (hT0 : 0 ≤ T) (hT : T ≤ CT * ℓ / (c₁ * Λ')) (hr : r = Λ' * ℓ * M) :
    1 / M ≤ ND / (36 * (CA * M ^ 2 * ℓ)) ∧
    16 * (ND / (36 * (CA * M ^ 2 * ℓ))) ≤ α₂ ∧
    Nα + 8 * T / (ND / (36 * (CA * M ^ 2 * ℓ))) < r ∧
    CL * (Nα + 8 * T / (ND / (36 * (CA * M ^ 2 * ℓ)))) *
        Real.log (α₂ / (ND / (36 * (CA * M ^ 2 * ℓ)))) ≤
      n * (ND / (36 * (CA * M ^ 2 * ℓ))) * α₂ ∧
    4 * CH * M ^ 2 * ℓ ^ 2 / (n * (ND / (36 * (CA * M ^ 2 * ℓ))) * α₂) +
        8 * T / (ND / (36 * (CA * M ^ 2 * ℓ))) <
      ND - (CA * M ^ 2 * ℓ * (16 * (ND / (36 * (CA * M ^ 2 * ℓ)))) + 2 * (CB * M * ℓ)) := by sorry

end SymBoolFunc
