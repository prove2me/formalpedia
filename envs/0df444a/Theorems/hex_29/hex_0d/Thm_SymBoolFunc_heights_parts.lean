-- Prove2me | Theorems.hex_29.hex_0d.Thm_SymBoolFunc_heights_parts
-- name    : SymBoolFunc.heights_parts
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.939436+00:00
-- url     : https://prove2.me/theorems/290da819-e115-523b-9a3a-c91c3d99e829
-- title:
--   Assembly of Proposition 6.7 (Heights) from the separation bounds
-- statement:
--   **Constants.** $c_1=e^{-3/2}/32$ and $C_d=4(10+224e^{3})$ are the constants of Theorem 4.1 (Central recurrence); $C_h$ (and $C_T$) are the positive constants of Proposition 5.8 (Standing bounds), fixed once and for all; $c_\eta=\min(1,c_1)/400$; $C_K=C_T/(c_\eta c_1)$; $C_1=(\log(4C_d)+10+C_h)\cdot\frac4{c_1}+C_K+\frac{2C_h}{c_1}$; $C_2=C_1+\frac{16}{c_1}+2C_K$; $C_3=C_1+(\log(16C_d/c_1+1)+5+C_h)\cdot\frac4{c_1}+\frac{64C_h}{c_1}$; $C_f=C_1+\log(2C_d)+5+C_h+C_h/c_\eta+\log\frac1{4c_\eta^2}$; $C_E=C_2+C_3+\frac4{c_1}+C_f$.
--
--   **Setting.** We use the standing data (profile with deficit at least $r$, sign word $Z$), the central recurrence $y$ with minimal polynomial $P$ of degree $d$ (Theorem 4.1), a working block ($t$ with $2t<n$, $u=n-2t$, $y=Z$ on $I=\{t+1,\dots,n-t-1\}$, $u-1\ge u_0$), with $w=u/u_0$, $\kappa=u/n$, $\sigma=128\kappa$, $S=u^2/n$, $\mathfrak e=Z_t-y_t$, and a filter at threshold $\eta$ (Definition 6.2) with $K$ removed roots, denominator $\mathcal D$, filtered word $X$, retained recurrence $v$ and filtered defects $E_k=X_k-v_k$. Here $M=\lfloor\sqrt{n/r}\rfloor$, $\ell=\log(n+3)$, $\Lambda=R/\ell$ with $R=r/M$, $T=\sum_\lambda|\log|\lambda||$ is the total drift of $P$ (roots with multiplicity), $\bar n=\lfloor n/2\rfloor$, and $H_0=C_EM\ell/w$. Let $A$ be a short integer annihilator of $P$ (Lemma 5.1: $A\in\mathbb Z[z]$, $P\mid A$, $\deg A<2d$, $A(0)\ne0$, $\|A\|_1\le8d^2$), with $d_A=\deg A$ and $h_A=\max(1,\log\|A\|_1)$. Let $V\in\mathbb R$ and $\omega:\mathbb Z\to\mathbb C$, and put $L=M\ell/w$.
--
--   **Hypotheses.**
--   - $w\ge1$, $0<\kappa\le1/128$, $u>0$, $L>0$, $M\ge2$, $\ell>1$, $M\le e^{\ell}$, $u\le n$, $2t<n$, and the defining relations $\sigma=128\kappa$, $\kappa=u/n$, $S=u^2/n$, $u=n-2t$;
--   - $\eta>0$ and $c_\eta/M\le\eta\le\kappa/8$;
--   - $|X_k|\le e^{\ell}$ for $0\le k\le n$;
--   - $K\le T/\eta\le C_KM\ell/(\Lambda w)$ and $K+1<u$;
--   - $1\le d_A\le u$, $d_A\le2C_dM^2\ell$, $h_A\le C_h\ell$;
--   - $\mathcal D(\mathsf S)\omega=0$, $X_k=v_k+\omega_k$ for $t<k<n-t$, and $X_t-v_t=\mathfrak e+\omega_t$;
--   - $V\ge0$, $|v_k|\le V$ for $t\le k\le n-t-1$, and for every integer $k\le n-t-1$
--   $$|\omega_k|\le2V\sqrt{2(u-1)}\;4^K\,e^{-\sigma(n-t-1-k)/2};$$
--   - $V\le e^{C_1L}$, $\;2V\sqrt{2(u-1)}\,4^Ke^{\sigma/2}\le e^{C_2L}$, and $\;e^{\ell}+V\sqrt{2d_A/\kappa}\;e^{h_A+16h_A/\kappa+\kappa/4}e^{\kappa/2}\le e^{(C_3+4/c_1)L}$.
--
--   **Conclusion.** With $H_0=C_EM\ell/w$:
--   1. **(a)** $K\le T/\eta\le C_KM\ell/(\Lambda w)$, $K+1<u$, and $|X_k|\le e^{\ell}$ for $0\le k\le n$;
--   2. **(b)** $|v_k|\le e^{H_0}$ for $t\le k\le n-t-1$;
--   3. **(c)** $|E_{n-t-s}|\le e^{H_0-64\kappa s}$ for $1\le s<u$, and $|E_{t-s}|\le e^{H_0+\kappa s/2}$, $|E_{n-t+s}|\le e^{H_0+\kappa s/2}$ for $0\le s\le t$;
--   4. **(d)** with $q_t=t/(n-t)$,
--   $$\sum_{k=0}^{t}q_t^{\,t-k}|E_k|,\qquad\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|,\qquad\sum_{t<k<n-t}q_t^{-(n-t-k)}|E_k|$$
--   are each at most $e^{H_0}/\kappa$, and $q_t\le e^{-2\kappa}$, $q_t^{-1}\le e^{2.01\kappa}$;
--   5. **(e)** if $y_t\ne Z_t$, there is a two-sided sequence $\omega$ with $\mathcal D(\mathsf S)\omega=0$, $E_k=\omega_k$ for $t<k<n-t$, $E_t=\mathfrak e+\omega_t$ and $|\omega_t|\le e^{H_0-64S}$;
--   6. **(f)** for every $\tau$ with $4\eta\le\tau\le1/16$ and every $z$ with $|z|=e^{2\tau}$, the series $\sum_{j\ge1}v_{\bar n-j}z^{-j}$ converges, and $R_v(z)=-\sum_{j\ge1}v_{\bar n-j}z^{-j}$ satisfies $|R_v(z)|\le e^{C_EM\ell}$.
--
--   This lemma carries out the proof of Proposition 6.7 once the separation bounds of Proposition 6.6 (the bounds on $v$ and $\omega$ in the hypotheses) and the numerical height estimates are available; the main Lean proof of Proposition 6.7 checks these hypotheses for large $\Lambda$ and then applies it.
--
--   **Formalization Note.** Part (a) of the conclusion repeats hypotheses; it is included so that the conclusion matches the full statement `HeightsHold`. The structures `Standing`, `CentralData`, `WorkingBlock`, `FilterData`, `ShortAnnihilator` package the data above.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5, proof of Proposition 6.7 (prop:filtered-defect-heights); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean#L1093-L1281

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

theorem heights_parts {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}
    {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η) (A : ShortAnnihilator C)
    {V : ℝ} {ω : ℤ → ℂ} (hw1 : 1 ≤ W.w) (hκ0 : 0 < W.kappa) (hκ1 : W.kappa ≤ 1 / 128)
    (hσκ : W.sigma = 128 * W.kappa) (hκu : W.kappa = W.u / n)
    (hSgu : W.bigS = (W.u : ℝ) ^ 2 / n) (hupos : (0 : ℝ) < W.u)
    (hLpos : 0 < (scaleM Λs n : ℝ) * ellOf n / W.w)
    (hη0 : 0 < η) (hη : cEta / (scaleM Λs n : ℝ) ≤ η) (hηκ : η ≤ W.kappa / 8)
    (hM2 : (2 : ℝ) ≤ scaleM Λs n) (hℓ1 : 1 < ellOf n)
    (hX : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n))
    (hωD : TwoSidedPolynomialRecurrence ω F.Df)
    (hXvω : ∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.X k = F.v k + ω k)
    (he : F.X W.t - F.v W.t = W.e + ω W.t)
    (hvb : ∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 → ‖F.v k‖ ≤ V)
    (hωb : ∀ k : ℤ, k ≤ (n : ℤ) - W.t - 1 →
      ‖ω k‖ ≤ 2 * V * Real.sqrt (2 * ((W.u - 1 : ℕ) : ℝ)) * 4 ^ F.K *
        Real.exp (-W.sigma * (((n : ℤ) - W.t - 1 - k : ℤ) : ℝ) / 2))
    (hV0 : 0 ≤ V) (hV : V ≤ Real.exp (hgtC1 * ((scaleM Λs n : ℝ) * ellOf n / W.w)))
    (hQ1 : 2 * V * Real.sqrt (2 * ((W.u - 1 : ℕ) : ℝ)) * 4 ^ F.K * Real.exp (W.sigma / 2) ≤
      Real.exp (hgtC2 * ((scaleM Λs n : ℝ) * ellOf n / W.w)))
    (hQ2 : Real.exp (ellOf n) + V * Real.sqrt (2 * A.A.natDegree / W.kappa) *
      Real.exp (intHeight A.A + 16 * intHeight A.A / W.kappa + W.kappa / 4) *
        Real.exp (W.kappa / 2) ≤
      Real.exp ((hgtC3 + 4 / cOne) * ((scaleM Λs n : ℝ) * ellOf n / W.w)))
    (hdAu : A.A.natDegree ≤ W.u) (hdA1 : 1 ≤ A.A.natDegree)
    (hdA2 : (A.A.natDegree : ℝ) ≤ 2 * CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n)
    (hhAC : intHeight A.A ≤ standingConsts.Ch * ellOf n)
    (hMℓe : (scaleM Λs n : ℝ) ≤ Real.exp (ellOf n)) (hun : W.u ≤ n)
    (hu : W.u = n - 2 * W.t) (h2t : 2 * W.t < n)
    (hK2 : totalDrift C.Pc / η ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w))
    (hKu : F.K + 1 < W.u) (hK1 : (F.K : ℝ) ≤ totalDrift C.Pc / η) :
    ((F.K : ℝ) ≤ totalDrift C.Pc / η ∧
      totalDrift C.Pc / η ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w) ∧
      F.K + 1 < W.u ∧ ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n)) ∧
    (∀ k : ℤ, (W.t : ℤ) ≤ k → k ≤ (n : ℤ) - W.t - 1 →
      ‖F.v k‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w)) ∧
    ((∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w - 64 * W.kappa * s)) ∧
     (∀ s : ℕ, s ≤ W.t →
      ‖F.E ((W.t : ℤ) - s)‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w + W.kappa * s / 2) ∧
      ‖F.E ((n : ℤ) - W.t + s)‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w + W.kappa * s / 2))) ∧
    (∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤
        Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa ∧
      W.qt ≤ Real.exp (-2 * W.kappa) ∧ W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa)) ∧
    (W.HasDefect → ∃ ω : ℤ → ℂ, TwoSidedPolynomialRecurrence ω F.Df ∧
      (∀ k : ℤ, (W.t : ℤ) < k → k < (n : ℤ) - W.t → F.E k = ω k) ∧
      F.E W.t = W.e + ω W.t ∧
      ‖ω W.t‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w - 64 * W.bigS)) ∧
    (∀ τ : ℝ, 4 * η ≤ τ → τ ≤ 1 / 16 → ∀ z : ℂ, ‖z‖ = Real.exp (2 * τ) →
      Summable (fun j : ℕ ↦ F.v ((n / 2 : ℕ) - (j + 1 : ℕ)) * z⁻¹ ^ (j + 1)) ∧
      ‖gfOuter F.v n z‖ ≤ Real.exp (hgtCE * scaleM Λs n * ellOf n)) := by sorry

end SymBoolFunc
