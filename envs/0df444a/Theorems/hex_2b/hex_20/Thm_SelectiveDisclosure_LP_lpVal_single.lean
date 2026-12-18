-- Prove2me | Theorems.hex_2b.hex_20.Thm_SelectiveDisclosure_LP_lpVal_single
-- name    : SelectiveDisclosure.LP.lpVal_single
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:02:41.021485+00:00
-- url     : https://prove2.me/theorems/2b20add6-cd5a-5c3c-9389-506023721a61
-- title:
--   Recommendation program at $\delta_\theta$: $V_v(\delta_\theta)=\max\{u(\theta),v\}$
-- statement:
--   **Value of the recommendation program at a degenerate belief.**
--
--   Let $(\Theta, A, \pi_0, u^s, u^r)$ be an environment with finite $\Theta$ and nonempty finite $A$. Let $v \in \mathbb R$ be an outside value. Let $V_v(b)$ be the value of the obedient recommendation program at the belief $b$: the supremum of
--
--   $$
--   \sum_{\theta}\sum_{o} J(\theta,o)\,\mathrm{val}(o)
--   $$
--
--   over nonnegative obedient joint distributions $J$ of states and recommendations $o \in A \cup \{\text{conceal}\}$ with state marginal $b$, where $\mathrm{val}(a) = u^s(a)$ and $\mathrm{val}(\text{conceal}) = v$.
--
--   Write $\delta_\theta$ for the point mass at $\theta$, and $u(\theta) = \bar u(\delta_\theta)$ for the sender's payoff when the receiver knows the state is $\theta$. Then
--
--   $$
--   V_v(\delta_\theta) = \max\{u(\theta),\, v\}.
--   $$
--
--   Once the state is known, the best the sender can do is either to recommend the sender-preferred best reply in state $\theta$ (worth $u(\theta)$) or to conceal (worth $v$). In the bounded-support case of the constructive proof of footnote 10, this pins down the continuation value of the type-$N$ sender at histories that have already revealed the state.
--
--   **Formalization Note.** The program is `LP.lpVal E v` from the definition module `SelectiveDisclosure_recLP`, and $\delta_\theta$ is `Pi.single θ 1`.
-- source:
--   Auxiliary to the constructive proof of footnote 10 (p. 10, PDF 11) of Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1 (bounded-support case): value of the obedient recommendation program at a degenerate belief.

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

namespace SelectiveDisclosure

theorem LP.lpVal_single {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (v : ℝ) (θ : Θ) :
    LP.lpVal E v (Pi.single θ 1) = max (E.uState θ) v := by sorry

end SelectiveDisclosure
