-- Prove2me | Theorems.hex_02.hex_e3.Thm_SymBoolFunc_filtered_defect_heights_prime
-- name    : SymBoolFunc.filtered_defect_heights_prime
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.315496+00:00
-- url     : https://prove2.me/theorems/02e3ff17-4647-5ca3-928f-7f23913b4bc5
-- title:
--   Proposition 6.7 (Heights), with explicit constants $C_K$ and $C_E$
-- statement:
--   **Constants.** $c_1=e^{-3/2}/32$ and $C_d=4(10+224e^{3})$ are the constants of Theorem 4.1 (Central recurrence); $C_h$ (and $C_T$) are the positive constants of Proposition 5.8 (Standing bounds), fixed once and for all; $c_\eta=\min(1,c_1)/400$; $C_K=C_T/(c_\eta c_1)$; $C_1=(\log(4C_d)+10+C_h)\cdot\frac4{c_1}+C_K+\frac{2C_h}{c_1}$; $C_2=C_1+\frac{16}{c_1}+2C_K$; $C_3=C_1+(\log(16C_d/c_1+1)+5+C_h)\cdot\frac4{c_1}+\frac{64C_h}{c_1}$; $C_f=C_1+\log(2C_d)+5+C_h+C_h/c_\eta+\log\frac1{4c_\eta^2}$; $C_E=C_2+C_3+\frac4{c_1}+C_f$.
--
--   For all sufficiently large $\Lambda_*$, and then all sufficiently large $n$ (depending on $\Lambda_*$), the following holds. Let the standing data, the central recurrence and a working block be given (as below), let $\eta$ be an admissible threshold, i.e.
--   $$\frac{c_\eta}{M}\le\eta\le\frac{\kappa}{8},$$
--   and consider any filter at threshold $\eta$ (Definition 6.2; this includes $u\le n/128$).
--
--   We use the standing data (profile with deficit at least $r$, sign word $Z$), the central recurrence $y$ with minimal polynomial $P$ of degree $d$ (Theorem 4.1), a working block ($t$ with $2t<n$, $u=n-2t$, $y=Z$ on $I=\{t+1,\dots,n-t-1\}$, $u-1\ge u_0$), with $w=u/u_0$, $\kappa=u/n$, $\sigma=128\kappa$, $S=u^2/n$, $\mathfrak e=Z_t-y_t$, and a filter at threshold $\eta$ (Definition 6.2) with $K$ removed roots, denominator $\mathcal D$, filtered word $X$, retained recurrence $v$ and filtered defects $E_k=X_k-v_k$. Here $M=\lfloor\sqrt{n/r}\rfloor$, $\ell=\log(n+3)$, $\Lambda=R/\ell$ with $R=r/M$, $T=\sum_\lambda|\log|\lambda||$ is the total drift of $P$ (roots with multiplicity), $\bar n=\lfloor n/2\rfloor$, and $H_0=C_EM\ell/w$.
--
--   Then:
--   1. **(a)** $K\le T/\eta\le C_KM\ell/(\Lambda w)$, $K+1<u$, and $|X_k|\le e^{\ell}$ for $0\le k\le n$;
--   2. **(b)** $|v_k|\le e^{H_0}$ for $t\le k\le n-t-1$;
--   3. **(c)** $|E_{n-t-s}|\le e^{H_0-64\kappa s}$ for $1\le s<u$, and $|E_{t-s}|\le e^{H_0+\kappa s/2}$, $|E_{n-t+s}|\le e^{H_0+\kappa s/2}$ for $0\le s\le t$;
--   4. **(d)** with $q_t=t/(n-t)$,
--   $$\sum_{k=0}^{t}q_t^{\,t-k}|E_k|,\qquad\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|,\qquad\sum_{t<k<n-t}q_t^{-(n-t-k)}|E_k|$$
--   are each at most $e^{H_0}/\kappa$, and $q_t\le e^{-2\kappa}$, $q_t^{-1}\le e^{2.01\kappa}$;
--   5. **(e)** if $y_t\ne Z_t$, there is a two-sided sequence $\omega$ with $\mathcal D(\mathsf S)\omega=0$, $E_k=\omega_k$ for $t<k<n-t$, $E_t=\mathfrak e+\omega_t$ and $|\omega_t|\le e^{H_0-64S}$;
--   6. **(f)** for every $\tau$ with $4\eta\le\tau\le1/16$ and every $z$ with $|z|=e^{2\tau}$, the series $\sum_{j\ge1}v_{\bar n-j}z^{-j}$ converges, and $R_v(z)=-\sum_{j\ge1}v_{\bar n-j}z^{-j}$ satisfies $|R_v(z)|\le e^{C_EM\ell}$.
--
--   This proposition shows that all heights (logarithms of a priori bounds) of the filtered data are $O(M\ell)$; it is used in the far-sector Lemma 7.4, in the root count Lemma 8.1 and in the endpoint comparison Theorem 9.2.
--
--   **Formalization Note.** "For large $\Lambda$" is expressed as `∀ᶠ Λ_* in atTop, ∀ᶠ n in atTop`. Compared with the paper, the constants are explicit ($C_K$, $C_E$ above), part (e) also records $E=\omega$ on $I$, and part (f) also asserts convergence of the outer series defining $R_v$. The data are packaged in the structures `Standing`, `CentralData`, `WorkingBlock` and `FilterData`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5, Proposition 6.7 (prop:filtered-defect-heights), with explicit constants. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean#L1322-L1473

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem filtered_defect_heights_prime : HeightsHold hgtCK hgtCE := by sorry

end SymBoolFunc
