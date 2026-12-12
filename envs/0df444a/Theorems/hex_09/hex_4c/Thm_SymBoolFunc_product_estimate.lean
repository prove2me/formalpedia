-- Prove2me | Theorems.hex_09.hex_4c.Thm_SymBoolFunc_product_estimate
-- name    : SymBoolFunc.product_estimate
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:43.29416+00:00
-- url     : https://prove2.me/theorems/094cd60f-4d1b-5b3b-a606-624fd72c8f5e
-- title:
--   Combinatorial product estimate underlying (8.10)
-- statement:
--   Let $K\in\mathbb N$, $\lambda_0,\dots,\lambda_{K-1}\in\mathbb C$, $p$ a (decidable) predicate on $\mathbb C$, $\mathcal R_s$ and $\mathcal N_a$ finite multisets of complex numbers, $g,\mathrm{fac}:\mathbb C\to\mathbb R$, $\mathrm{rem}:\{0,\dots,K-1\}\to\mathbb R$, and $c,B\in\mathbb R$ with $c\ge1$. Assume:
--   1. $\mathcal N_a+\{\lambda_i:\ p(\lambda_i)\}\le\mathcal R_s$ as multisets (the second summand is the multiset of the values $\lambda_i$ with $p(\lambda_i)$);
--   2. $g(a)\ge1$ for all $a\in\mathcal R_s$, and $\prod_{a\in\mathcal R_s}g(a)\le B$ (product with multiplicity);
--   3. $0\le\mathrm{fac}(a)\le g(a)$ for all $a\in\mathcal N_a$;
--   4. $\mathrm{rem}(i)\ge0$ for all $i$; $\mathrm{rem}(i)\le c\,g(\lambda_i)$ whenever $p(\lambda_i)$ holds, and $\mathrm{rem}(i)\le c$ otherwise.
--
--   Then
--   $$\Bigl(\prod_{i=0}^{K-1}\mathrm{rem}(i)\Bigr)\prod_{a\in\mathcal N_a}\mathrm{fac}(a)\le c^K B .$$
--
--   This is the bookkeeping of the product estimate (8.10) in Step 3 of the proof of Lemma 8.1: removed roots cost at most $c\,g(\lambda_i)$ when they lie in the separated set $\mathcal R_*$ and at most $c$ otherwise, retained factors cost at most $g$, and the separation (8.4) bounds the product of $g$ over $\mathcal R_*$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, auxiliary lemma of the Lean formalization, used for (8.10) in Step 3 of the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCountFactors.lean#L237-L300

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

namespace SymBoolFunc

open Complex

open scoped Real

open Finset in

theorem product_estimate {K : ℕ} (lam : Fin K → ℂ) (p : ℂ → Prop) [DecidablePred p]
    (Rs Na : Multiset ℂ) (g fac : ℂ → ℝ) (rem : Fin K → ℝ) {c B : ℝ} (hc : 1 ≤ c)
    (hsub : Na + (univ.val.map lam).filter p ≤ Rs) (hg1 : ∀ a ∈ Rs, 1 ≤ g a)
    (hB : (Rs.map g).prod ≤ B) (hfac0 : ∀ a ∈ Na, 0 ≤ fac a) (hfac : ∀ a ∈ Na, fac a ≤ g a)
    (hrem0 : ∀ i, 0 ≤ rem i) (hrem1 : ∀ i, p (lam i) → rem i ≤ c * g (lam i))
    (hrem2 : ∀ i, ¬ p (lam i) → rem i ≤ c) :
    (∏ i, rem i) * (Na.map fac).prod ≤ c ^ K * B := by sorry

end SymBoolFunc
