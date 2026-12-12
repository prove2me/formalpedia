-- Prove2me | Theorems.hex_44.hex_69.Thm_SymBoolFunc_far_sector_core
-- name    : SymBoolFunc.far_sector_core
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:27.395869+00:00
-- url     : https://prove2.me/theorems/44696408-49d1-5a90-8aa9-4453e2a28101
-- title:
--   Analytic core of Lemma 7.4: contour bound for the far component
-- statement:
--   Let $v:\mathbb Z\to\mathbb C$ be a two-sided sequence with minimal polynomial $P$. Let $\eta,\tau,\alpha$ be real with $\eta>0$, $4\eta\le\tau$, $4\tau\le\alpha\le1/16$, and suppose every root $a$ of $P$ satisfies $e^{-\eta}\le|a|\le e^{\eta}$ and has angle $|\arg(-a)|\ne\alpha$. Let $n\ge1$, $\bar n=\lfloor n/2\rfloor$, and $R_0=e^{2\tau}$. Put
--   $$R^{\rm out}_v(w)=-\sum_{j\ge1}v_{\bar n-j}w^{-j},\qquad G(w)=\sum_{a}g(w,a^{-1}),\quad g(w,b)=\log\Bigl|\frac{R_0^2-\overline bw}{R_0(w-b)}\Bigr|,$$
--   the sum over the roots of $P$ with multiplicity. Let $E_0,G_m$ be real numbers such that
--   1. $|R^{\rm out}_v(w)|\le E_0$ whenever $|w|=e^{2\tau}$;
--   2. $G(w)\le G_m$ whenever $|w|=e^{\tau}$ or $|w|=e^{-\tau}$;
--   3. $G(-e^{\rho+i\alpha})\le G_m$ and $G(-e^{\rho-i\alpha})\le G_m$ for every real $|\rho|\le\tau$.
--
--   Let $v_{\rm near}$ be the component of $v$ on the roots of $P$ of angle below $\alpha$. Then every complex polynomial $f$ with $\deg f\le n\alpha^2/2$ satisfies, with $\langle f,a\rangle=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)a_k$ and $\|G\|_{x_0}=\max_{|x|\le x_0}|G(x)|$,
--   $$\bigl|\langle f,v\rangle-\langle f,v_{\rm near}\rangle\bigr|\le\frac{4\pi+4\tau}{2\pi}\,E_0e^{G_m}\cdot e^{\tau/2}\,\|\mathcal Bf\|_{\frac43n\alpha}\,\bigl(2\cos(\alpha/2)\bigr)^n\,e^{n\tau^2/2}.$$
--
--   Lemma 7.4 follows from this by choosing $\alpha$ with Lemma 7.3 (which supplies $G_m$) and bounding $E_0$ by Proposition 6.7(f).
--
--   **Formalization Note.** $v_{\rm near}$ is `seqComponent P S v` for the finite set $S$ of distinct roots of $P$ of angle $<\alpha$: the summand of $v$ annihilated by the factor $\prod_{a\in S}(z-a)^{m_a}$ of $P$ in the decomposition of $v$ along that factor and its complement.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.4, proof of Lemma 7.4 (lem:far-sector). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FarSector.lean#L326-L577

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

open Complex MeasureTheory in

theorem far_sector_core {v : ℤ → ℂ} {P : ℂ[X]} (hv : IsMinimalPolynomial v P) {η τ α : ℝ}
    (hη : 0 < η) (hητ : 4 * η ≤ τ) (hτα : 4 * τ ≤ α) (hα : α ≤ 1 / 16)
    (hroots : ∀ a ∈ P.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (hangle : ∀ a ∈ P.roots, rootAngle a ≠ α) {n : ℕ} (hn : 0 < n) {E₀ Gm : ℝ}
    (hE : ∀ w : ℂ, ‖w‖ = Real.exp (2 * τ) → ‖gfOuter v n w‖ ≤ E₀)
    (hGc : ∀ w : ℂ, (‖w‖ = Real.exp τ ∨ ‖w‖ = Real.exp (-τ)) →
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) w a⁻¹).sum ≤ Gm)
    (hGr : ∀ ρ : ℝ, |ρ| ≤ τ →
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ + α * I)) a⁻¹).sum ≤
        Gm ∧
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ - α * I)) a⁻¹).sum ≤
        Gm)
    (f : ℂ[X]) (hdeg : (f.natDegree : ℝ) ≤ n * α ^ 2 / 2) :
    ‖testPairing n f v -
        testPairing n f (seqComponent P (P.roots.toFinset.filter fun a ↦ rootAngle a < α) v)‖ ≤
      (4 * π + 4 * τ) / (2 * π) * (E₀ * Real.exp Gm) *
        (Real.exp (τ / 2) * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
          (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2)) := by sorry

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc
