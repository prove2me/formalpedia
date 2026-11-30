-- Prove2me | Theorems.hex_3c.hex_a8.Thm_FoundationsML_MultiClass_background_discriminative_optimality_order_preserving
-- name    : FoundationsML.MultiClass.background_discriminative_optimality_order_preserving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:39:13.01713+00:00
-- url     : https://prove2.me/theorems/3ca8ac79-1d30-5700-b878-45ffa1c12834
-- title:
--   Background discriminative method $\psi(f_c)+s(\sum_k t(f_k))$: optimality equation (17) and order preservation (Zhang, Thm 14)
-- statement:
--   This is Theorem 14 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.1), together with the optimality equation (17). Zhang states the theorem without proof ("quite straight-forward. We shall skip the proof"). It concerns the *unconstrained background discriminative method*, Eq. (16), whose loss for an example of class $c$ is
--   $$
--   \Psi_c(f)=\psi(f_c)+s\Big(\sum_{k=1}^Kt(f_k)\Big).
--   $$
--   The second term is a label-independent normalization. Special cases include multinomial logistic regression ($\psi(u)=-u$, $t(u)=e^u$, $s=\ln$) and the decoupled formulations with $s(u)=u$.
--
--   **Setting.** Let $\psi,t,s:\mathbb R\to\mathbb R$ be differentiable with $s'>0$ everywhere. For class weights $q_c\ge0$, the conditional risk is
--   $$
--   W(q,f)=\sum_{c=1}^Kq_c\,\psi(f_c)+s\Big(\sum_{c=1}^Kt(f_c)\Big).
--   $$
--   Assume the monotonicity hypothesis of Theorem 14: for $0\le a<a'$, any solution $x$ of $a\psi'(x)+t'(x)=0$ is strictly smaller than any solution $x'$ of $a'\psi'(x')+t'(x')=0$. In other words, the solution of $a\psi'(x)+t'(x)=0$ is an increasing function of $a\in[0,\infty)$.
--
--   **Statement.** Let $f$ minimize $W(q,\cdot)$ over $\mathbb R^K$, and write $\mu=s'\big(\sum_kt(f_k)\big)$.
--
--   1. (Optimality equation (17).) For every $c$,
--   $$q_c\,\psi'(f_c)+\mu\,t'(f_c)=0 .$$
--   2. (Order preservation.) If $q_i<q_j$, then $f_i<f_j$.
--
--   Order preservation implies that the plug-in rule $\arg\max_kf_k$ applied to an optimal score vector selects a Bayes label. This is the property behind Zhang's claim that the method is infinite-sample consistent. Equation (17) is the "probability model" of the method: it links each optimal score $f_c$ to the class probability $q_c$.
--
--   **Formalization Note.** The monotonicity hypothesis is stated for arbitrary solutions $x,x'$, so it does not presuppose that solutions are unique. Labels are `Fin K`.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.4.1, Eqs. (16)-(17) and Theorem 14 (s' > 0, solution of a psi'(x) + t'(x) = 0 increasing in a >= 0)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem background_discriminative_optimality_order_preserving {K : ℕ} (ψ t s : ℝ → ℝ) (hψ : Differentiable ℝ ψ) (ht : Differentiable ℝ t)
    (hs : Differentiable ℝ s) (hs' : ∀ x, 0 < deriv s x)
    (hinc : ∀ a a' x x' : ℝ, 0 ≤ a → a < a' →
      a * deriv ψ x + deriv t x = 0 → a' * deriv ψ x' + deriv t x' = 0 → x < x')
    (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, ∑ c, q c * ψ (f c) + s (∑ c, t (f c)) ≤
      ∑ c, q c * ψ (g c) + s (∑ c, t (g c))) :
    (∀ c, q c * deriv ψ (f c) + deriv s (∑ k, t (f k)) * deriv t (f c) = 0) ∧
    (∀ i j : Fin K, q i < q j → f i < f j) := by sorry

end FoundationsML.MultiClass
