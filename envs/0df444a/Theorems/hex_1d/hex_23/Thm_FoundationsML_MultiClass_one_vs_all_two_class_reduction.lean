-- Prove2me | Theorems.hex_1d.hex_23.Thm_FoundationsML_MultiClass_one_vs_all_two_class_reduction
-- name    : FoundationsML.MultiClass.one_vs_all_two_class_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:35:17.256721+00:00
-- url     : https://prove2.me/theorems/1d2394e5-b324-5bb3-aa9a-e7c1bb264bbe
-- title:
--   One-vs-all: $\inf_{f_1\ge f_2}[V(q_1,f_1)+V(q_2,f_2)]$ is attained on the diagonal (Zhang, proof of Theorem 11)
-- statement:
--   This is the key step in the proof of Theorem 11 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1236). It is the claim that, in the one-vs-all conditional risk, the infimum over $f_1\ge f_2$ is attained on the diagonal $f_1=f_2$. It is stated here under the corrected hypothesis $\varphi'(0)<0$.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be convex and differentiable with $\varphi'(0)<0$. For $q\in[0,1]$ and $f\in\mathbb R$ write
--   $$
--   V_\varphi(q,f)=q\,\varphi(f)+(1-q)\,\varphi(-f)
--   $$
--   for the binary conditional risk of the one-vs-all method (14).
--
--   **Statement.** Let $0\le q_1<q_2\le1$ and $f_2\le f_1$. Then there is $t\in[f_2,f_1]$ such that
--   $$
--   2\,V_\varphi\Big(\frac{q_1+q_2}2,\,t\Big)\ \le\ V_\varphi(q_1,f_1)+V_\varphi(q_2,f_2).
--   $$
--   In particular,
--   $$
--   \inf_{f_1\ge f_2}\big[V_\varphi(q_1,f_1)+V_\varphi(q_2,f_2)\big]=\inf_{f_1=f_2}\big[V_\varphi(q_1,f_1)+V_\varphi(q_2,f_2)\big]=2\inf_f V_\varphi\Big(\frac{q_1+q_2}2,f\Big).
--   $$
--
--   The second equality holds because $V_\varphi$ is affine in $q$. This is the first equality in Zhang's displayed chain in the proof of Theorem 11, which bounds the excess one-vs-all risk below by $2V_\varphi(\frac{q_1+q_2}2)-V_\varphi(q_1)-V_\varphi(q_2)$.
--
--   **Remark on hypotheses.** Zhang derives this step from the order-preserving property (Theorem 9), whose proof uses $\varphi'(0)<0$. The paper asserts that this follows from its assumptions, but it does not: $\varphi(z)=e^{-z}+z$ is a counterexample. The statement here assumes $\varphi'(0)<0$ explicitly. It needs neither $\varphi(z)<\varphi(-z)$ for $z>0$ nor boundedness from below.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1236, proof of Theorem 11 (first equality of the displayed chain), with the hypothesis phi'(0)<0 made explicit

import Mathlib

namespace FoundationsML.MultiClass

theorem one_vs_all_two_class_reduction (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hd0 : deriv φ 0 < 0) (q₁ q₂ f₁ f₂ : ℝ) (hq1 : 0 ≤ q₁) (hq12 : q₁ < q₂) (hq2 : q₂ ≤ 1)
    (hf : f₂ ≤ f₁) :
    ∃ t, f₂ ≤ t ∧ t ≤ f₁ ∧
      2 * ((q₁ + q₂) / 2 * φ t + (1 - (q₁ + q₂) / 2) * φ (-t)) ≤
        (q₁ * φ f₁ + (1 - q₁) * φ (-f₁)) + (q₂ * φ f₂ + (1 - q₂) * φ (-f₂)) := by sorry

end FoundationsML.MultiClass
