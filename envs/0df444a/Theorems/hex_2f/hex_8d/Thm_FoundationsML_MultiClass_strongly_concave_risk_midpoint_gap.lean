-- Prove2me | Theorems.hex_2f.hex_8d.Thm_FoundationsML_MultiClass_strongly_concave_risk_midpoint_gap
-- name    : FoundationsML.MultiClass.strongly_concave_risk_midpoint_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:46.662156+00:00
-- url     : https://prove2.me/theorems/2f8d135e-c29e-4708-bdeb-9546c6b2d4f2
-- title:
--   $V''\le-c$ implies $2V(\frac{q+q'}2)-V(q)-V(q')\ge\frac c4(q-q')^2$, so $c_\varphi=2/\sqrt c$ (Zhang, Remark 12)
-- statement:
--   This is the first claim of Remark 12 in Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1237). It shows that uniform strong concavity of the optimal binary conditional risk $V_\varphi$ gives the constant $c_\varphi$ required by Theorem 11.
--
--   **Setting.** Let $V:[0,1]\to\mathbb R$ be continuous on $[0,1]$ and twice differentiable on $(0,1)$. Suppose there is $c>0$ with
--   $$
--   V''(x)\le-c\qquad(0<x<1).
--   $$
--
--   **Statement.** For all $q,q'\in[0,1]$:
--
--   1. the midpoint gap satisfies
--   $$
--   2V\Big(\frac{q+q'}2\Big)-V(q)-V(q')\ \ge\ \frac c4\,(q-q')^2 ;
--   $$
--   2. consequently Theorem 11's condition holds with $c_\varphi=2/\sqrt c$:
--   $$
--   (q-q')^2\le c_\varphi^2\Big(2V\big(\tfrac{q+q'}2\big)-V(q)-V(q')\Big).
--   $$
--
--   For example, $V_\varphi(q)=4q(1-q)$ (least squares and squared hinge) has $V''=-8$, so $c_\varphi=2/\sqrt8=1/\sqrt2$, in agreement with Remark 12.
--
--   **Formalization Note.** The second derivative is `deriv (deriv V)`, assumed to exist on the open interval $(0,1)$. No differentiability is required at the endpoints.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1237, Remark 12 (first sentence: V''(q) <= -c < 0 implies the midpoint gap >= c(q-q')^2/4, c_phi = 2/sqrt c)

import Mathlib

namespace FoundationsML.MultiClass

open Set

theorem strongly_concave_risk_midpoint_gap (V : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hcont : ContinuousOn V (Icc 0 1))
    (hd : DifferentiableOn ℝ V (Ioo 0 1)) (hd2 : DifferentiableOn ℝ (deriv V) (Ioo 0 1))
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv V) x ≤ -c)
    (q q' : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1) :
    c * (q - q') ^ 2 / 4 ≤ 2 * V ((q + q') / 2) - V q - V q' ∧
    (q - q') ^ 2 ≤ (2 / Real.sqrt c) ^ 2 * (2 * V ((q + q') / 2) - V q - V q') := by sorry

end FoundationsML.MultiClass
