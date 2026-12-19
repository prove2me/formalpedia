-- Prove2me | Theorems.hex_02.hex_8d.Thm_SelectiveDisclosure_LP_recommend_ge_outside
-- name    : SelectiveDisclosure.LP.recommend_ge_outside
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:07:08.943416+00:00
-- url     : https://prove2.me/theorems/028d181a-335d-56f2-98b9-847da79de3c1
-- title:
--   Optimal recommendations are worth at least the outside value
-- statement:
--   This is the obedience/optimality property of the recommendation linear program used in the equilibrium construction for Theorem 3 (Appendix G).
--
--   Let $\Theta$ and $A$ be finite sets of states and receiver actions, with receiver payoffs $u^r(\theta,a)$ and sender payoffs $u^s(a)$. Fix an outside value $v\in\mathbb R$ (the sender's value of "conceal") and a state marginal $b:\Theta\to\mathbb R$. A *joint* is a nonnegative function $J(\theta,o)$ of states $\theta$ and recommendations $o\in A\cup\{\varnothing\}$ with $\sum_o J(\theta,o)=b(\theta)$ for every $\theta$; it is *obedient* if for all $a,a'\in A$,
--
--   $$\sum_\theta J(\theta,a)\,\big(u^r(\theta,a)-u^r(\theta,a')\big)\ \ge\ 0 .$$
--
--   The program maximises $\sum_\theta\sum_o J(\theta,o)\,\mathrm{val}(o)$, where $\mathrm{val}(a)=u^s(a)$ and $\mathrm{val}(\varnothing)=v$.
--
--   **Claim.** If $J$ is an optimal obedient joint and some action $a$ is recommended with positive mass $P_a=\sum_\theta J(\theta,a)>0$, then at the receiver's posterior $q_a(\theta)=J(\theta,a)/P_a$ the sender-preferred best-reply value is at least the outside value:
--
--   $$v\ \le\ \bar u(q_a)=\max\{u^s(a'):a'\in A^*(q_a)\}.$$
--
--   In the equilibrium construction this guarantees that a certified history followed by a recommendation is never concealed in favour of the outside value, so the sender's disclosure choice after a recommendation is consistent with the design.
--
--   **Formalization Note** The program value is the supremum `LP.lpVal` of the objective over `LP.jointSet`; optimality is stated as equality of the objective with this supremum.
-- source:
--   Dai, Fudenberg, Pei (2026), Bayesian Persuasion with Selective Disclosure, Appendix G, proof of Theorem 3 (recommendation program at the certified history)

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

namespace SelectiveDisclosure

/-- An optimal obedient joint never recommends an action worth less (to the sender, at the
receiver's posterior) than the outside value `v`. -/
theorem LP.recommend_ge_outside {Θ A : Type*} [Fintype Θ] [Fintype A] (E : Environment Θ A)
    {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E b)
    (hopt : LP.lpObj E v J = LP.lpVal E v b) (a : A) (hm : 0 < ∑ θ, J θ (some a)) :
    v ≤ E.uBar (fun θ => J θ (some a) / ∑ θ', J θ' (some a)) := by
  sorry

end SelectiveDisclosure
