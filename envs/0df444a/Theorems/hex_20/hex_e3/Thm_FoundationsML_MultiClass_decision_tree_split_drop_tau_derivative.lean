-- Prove2me | Theorems.hex_20.hex_e3.Thm_FoundationsML_MultiClass_decision_tree_split_drop_tau_derivative
-- name    : FoundationsML.MultiClass.decision_tree_split_drop_tau_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:06:25.143167+00:00
-- url     : https://prove2.me/theorems/20e351dc-e65d-593a-8e27-ab1ccc7f7946
-- title:
--   Derivative of the constrained split drop $\Delta_G(q,\tau)$ in $\tau$ (Kearns–Mansour Lemma 4, Eq. (18))
-- statement:
--   This is the derivative computation (16)–(18) in the proof of Lemma 4 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 9. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** Let $G:\mathbb R\to\mathbb R$ be a splitting criterion. Fix $\gamma$ and $q$, and let $\tau\in(0,1)$. In the constrained minimization problem of the source, the parameter $\delta$ is set to
--   $$\delta=\frac{\gamma q(1-q)}{\tau(1-\tau)}.$$
--   The resulting drop of the potential, Eq. (15), is
--   $$\Delta_G(q,\tau)=G(q)-(1-\tau)\,G\Big(q-\frac{\gamma q(1-q)}{1-\tau}\Big)-\tau\,G\Big(q+\frac{\gamma q(1-q)}{\tau}\Big).$$
--
--   **Statement.** Suppose $G$ is differentiable at the points $q-\tau\delta$ and $q+(1-\tau)\delta$, with derivatives $G'(q-\tau\delta)$ and $G'(q+(1-\tau)\delta)$. Then $\tau\mapsto\Delta_G(q,\tau)$ is differentiable at $\tau$, and
--   $$\frac{\partial\Delta_G(q,\tau)}{\partial\tau}=G(q-\tau\delta)+\tau\delta\,G'(q-\tau\delta)-\Big[G\big(q+(1-\tau)\delta\big)-(1-\tau)\delta\,G'\big(q+(1-\tau)\delta\big)\Big].$$
--
--   This is Eq. (18) of the source. Geometrically, it is the difference at the point $q$ of the tangent lines to $G$ at $q-\tau\delta$ and at $q+(1-\tau)\delta$. Its sign determines where the minimizing $\tau$ lies, which is how Lemma 4 confines the minimizer to $[0.4,0.6]$ for the three criteria $4q(1-q)$, $H(q)$ and $2\sqrt{q(1-q)}$.
--
--   **Formalization Note.** The derivative of $G$ is passed as a function `G'` together with `HasDerivAt` hypotheses at the two points, so no global differentiability of $G$ is assumed.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 9, Eq. (15) and proof of Lemma 4, Eqs. (16)-(18). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_split_drop_tau_derivative (G G' : ℝ → ℝ) (γ q τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hp : HasDerivAt G (G' (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))))
      (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))))
    (hr : HasDerivAt G (G' (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ)))))
      (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))))) :
    HasDerivAt
      (fun s : ℝ => G q - (1 - s) * G (q - γ * q * (1 - q) / (1 - s)) -
        s * G (q + γ * q * (1 - q) / s))
      (G (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))) +
          τ * (γ * q * (1 - q) / (τ * (1 - τ))) *
            G' (q - τ * (γ * q * (1 - q) / (τ * (1 - τ)))) -
        (G (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ)))) -
          (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))) *
            G' (q + (1 - τ) * (γ * q * (1 - q) / (τ * (1 - τ))))))
      τ := by sorry

end FoundationsML.MultiClass
