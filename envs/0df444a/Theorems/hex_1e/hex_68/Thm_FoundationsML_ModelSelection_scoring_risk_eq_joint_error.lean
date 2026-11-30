-- Prove2me | Theorems.hex_1e.hex_68.Thm_FoundationsML_ModelSelection_scoring_risk_eq_joint_error
-- name    : FoundationsML.ModelSelection.scoring_risk_eq_joint_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:03.953874+00:00
-- url     : https://prove2.me/theorems/1e68239d-c747-5847-817c-b105623a7b1e
-- title:
--   $R(h)=\mathbb E_D[1_{f_h(x)\ne y}]=\mathbb E_{D_X}[\eta1_{h<0}+(1-\eta)1_{h\ge0}]$
-- statement:
--   The error of a real-valued hypothesis expressed through $\eta$ (Section 4.7, p. 74).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, $\eta:X\to[0,1]$ measurable, and $D$ a distribution on $X\times\{-1,+1\}$ with marginal $D_X$ and conditional label probability $\eta(x)=\mathbb P[y=+1\mid x]$, i.e. $D(A\times\{+1\})=\int_A\eta\,dD_X$ and $D(A\times\{-1\})=\int_A(1-\eta)\,dD_X$ for all measurable $A\subseteq X$. Let $h:X\to\mathbb R$ be measurable and let $f_h(x)=+1$ if $h(x)\ge0$, $f_h(x)=-1$ otherwise. Then
--   $$R(h)=\mathbb E_{(x,y)\sim D}\big[1_{f_h(x)\ne y}\big]=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}\big].$$
--
--   This is the derivation in Section 4.7 justifying the expression of $R(h)$ in terms of $\eta$ that underlies the Bayes scoring function $h^*=\eta-\frac12$, Lemma 4.5 and Theorem 4.7. The right-hand side is the platform definition `ScoringRisk`, so this theorem connects that definition to the joint-distribution error.
--
--   **Formalization Note.** Labels are encoded as `Bool` (`true` for $+1$, `false` for $-1$). The integrand on the left is $1_{h(x)<0}$ when $y=+1$ and $1_{h(x)\ge0}$ when $y=-1$, which is exactly $1_{f_h(x)\ne y}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 74, derivation of R(h) = E_x[eta(x)1_{h(x)<0} + (1-eta(x))1_{h(x)>=0}]

import Mathlib
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory Set

namespace FoundationsML.ModelSelection

/-- The error of a real-valued hypothesis in terms of `η` (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 74): for a distribution `D` on
`X × {−1,+1}` with marginal `D_X` and `η(x) = P[y = +1 | x]`, the expected binary error
`E_{(x,y)∼D}[1_{f_h(x) ≠ y}]` of the sign classifier `f_h` equals
`E_{x∼D_X}[η(x) 1_{h(x)<0} + (1 − η(x)) 1_{h(x)≥0}]` (`ScoringRisk`). -/
theorem scoring_risk_eq_joint_error {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (D : Measure (X × Bool))
    (hD_pos : ∀ A, MeasurableSet A → D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂DX)
    (hD_neg : ∀ A, MeasurableSet A →
      D (A ×ˢ {false}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂DX)
    (h : X → ℝ) (hh : Measurable h) :
    ∫ p, (if p.2 then (if h p.1 < 0 then (1 : ℝ) else 0) else (if 0 ≤ h p.1 then 1 else 0)) ∂D =
      ScoringRisk DX η h := by sorry

end FoundationsML.ModelSelection
