-- Prove2me | Theorems.hex_19.hex_fd.Thm_SelectiveDisclosure_recvBelief_simplex_support
-- name    : SelectiveDisclosure.recvBelief_simplex_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:27.112096+00:00
-- url     : https://prove2.me/theorems/19fdb749-f521-5f0e-a9aa-9a7e9ac99e78
-- title:
--   Receiver beliefs are probability vectors supported on consistent states
-- statement:
--   Let $\nu$ be a conditional probability system (CPS) on the feasible plays of the selective-disclosure game with type distribution $p$, and let $h=((\sigma_0,s_0),(\sigma_1,s_1),\dots)$ be a receiver information set that contains at least one feasible play. Write
--   $$
--   \mu(\theta\mid h)=\nu\bigl(\{\theta\}\bigm| h\bigr)
--   $$
--   for the receiver's belief about the state at $h$. Then:
--
--   1. $\mu(\cdot\mid h)$ is a probability vector on $\Theta$: its entries are nonnegative and sum to $1$;
--   2. $\mu(\cdot\mid h)$ is supported on the states consistent with $h$: if $\mu(\theta\mid h)>0$ then $\sigma(s\mid\theta)>0$ for every pair $(\sigma,s)$ in $h$.
--
--   This is the basic consistency property of receiver beliefs at every information set, on or off the equilibrium path: the receiver never assigns positive probability to a state under which a disclosed outcome is impossible. It is used to bound the receiver's action at off-path information sets in the existence results (footnote 10, Theorem 1, Theorem 3).
--
--   **Formalization Note** The belief is `recvBelief ν p h`, the real part of $\nu(\text{recvInfo}\,h)(\{P : P.\theta=\theta\})$; probability vectors are points of `stdSimplex ℝ Θ`.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 2 (receiver beliefs at information sets, p. 7) and Appendix A, Definition 3 (CPS, pp. 20-21)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE

namespace SelectiveDisclosure

theorem recvBelief_simplex_support {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (p : PMF ℕ) (ν : ConditionalLaw (Play Θ)) (hν : IsCPS p ν) (h : Hist Θ)
    (hne : (Play.recvInfo p h).Nonempty) :
    recvBelief ν p h ∈ stdSimplex ℝ Θ ∧
      ∀ θ, recvBelief ν p h θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0 := by sorry

end SelectiveDisclosure
