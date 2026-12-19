-- Prove2me | Theorems.hex_3b.hex_a5.Thm_SelectiveDisclosure_LP_lpVal_mono_outside
-- name    : SelectiveDisclosure.LP.lpVal_mono_outside
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:52:15.736103+00:00
-- url     : https://prove2.me/theorems/3ba5797d-ca5e-53df-9afe-ef5c6ecca4de
-- title:
--   Recommendation-program value is monotone in the outside value
-- statement:
--   This is a monotonicity property of the recommendation linear program used in the equilibrium construction for Theorem 3 (Appendix G).
--
--   Let $\Theta$ and $A$ be finite sets of states and receiver actions, with receiver payoffs $u^r(\theta,a)$ and sender payoffs $u^s(a)$. Fix a nonnegative state marginal $b:\Theta\to\mathbb R_{\ge 0}$. A *joint* is a nonnegative function $J(\theta,o)$ of states $\theta$ and recommendations $o\in A\cup\{\varnothing\}$ with $\sum_o J(\theta,o)=b(\theta)$ for every $\theta$ that is obedient: for all $a,a'\in A$,
--
--   $$\sum_\theta J(\theta,a)\,\big(u^r(\theta,a)-u^r(\theta,a')\big)\ \ge\ 0 .$$
--
--   For an outside value $v\in\mathbb R$ (the sender's value of the concealment recommendation $\varnothing$), the program value is
--
--   $$\Lambda(v,b)=\sup_{J}\ \sum_\theta\Big(\sum_{a\in A}J(\theta,a)\,u^s(a)+J(\theta,\varnothing)\,v\Big).$$
--
--   **Claim.** If $v\le v'$, then
--
--   $$\Lambda(v,b)\ \le\ \Lambda(v',b).$$
--
--   In the construction the outside value at a history is either the low value $v_L$ or the certification value $v_H\ge v_L$; this monotonicity lets bounds proved with one outside value be transferred to the other.
--
--   **Formalization Note** The program value is the supremum `LP.lpVal` of the objective `LP.lpObj` over `LP.jointSet`; the hypothesis that $b$ is nonnegative makes the feasible set nonempty (it contains the all-conceal joint).
-- source:
--   Dai, Fudenberg, Pei (2026), Bayesian Persuasion with Selective Disclosure, Appendix G, proof of Theorem 3 (recommendation program with outside value v_L or v_H)

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

namespace SelectiveDisclosure

/-- The value of the recommendation program is monotone in the outside (concealment) value. -/
theorem LP.lpVal_mono_outside {Θ A : Type*} [Fintype Θ] [Fintype A] (E : Environment Θ A)
    {v v' : ℝ} (hv : v ≤ v') {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    LP.lpVal E v b ≤ LP.lpVal E v' b := by
  sorry

end SelectiveDisclosure
