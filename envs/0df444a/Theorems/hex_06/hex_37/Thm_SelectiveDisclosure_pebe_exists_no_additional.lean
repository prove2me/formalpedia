-- Prove2me | Theorems.hex_06.hex_37.Thm_SelectiveDisclosure_pebe_exists_no_additional
-- name    : SelectiveDisclosure.pebe_exists_no_additional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:19.566258+00:00
-- url     : https://prove2.me/theorems/063729f8-1b7e-53de-96de-c9efada015e6
-- title:
--   PEBE attaining $\bar V(\pi_0)$ when the sender has no additional experiments ($p=\delta_0$)
-- statement:
--   This is the commitment benchmark of the selective-disclosure game when the sender has no capacity for additional experiments.
--
--   Let $\Theta$ and $A$ be finite with $A$ nonempty, and let the prior $\pi_0$ have full support. Suppose that $\sigma^*$ is the unique optimal experiment (Assumption 2): a Bayes-plausible distribution of beliefs attaining
--   $$\bar V(\pi_0)=\max_{\sigma\in\Sigma[\pi_0]}\ \mathbb E_{\pi\sim\sigma}\,\bar u(\pi).$$
--   Suppose further that the sender's type is $t=0$ with probability one, i.e. $p=\delta_0$, so that the sender runs only the initial experiment.
--
--   Then there is a perfect extended Bayesian equilibrium $(\sigma^s,\alpha,\nu)$ in which the sender's ex ante payoff equals the commitment payoff $\bar V(\pi_0)$.
--
--   The equilibrium has three components.
--
--   1. The sender commits to an initial experiment realizing $\sigma^*$.
--   2. The receiver plays a sender-preferred best reply to their naive belief.
--   3. The conditional probability system ranks the on-path initial experiment first and every off-path initial pair in its own lexicographic class.
--
--   This is the base case of the existence parts of Footnote 10, Theorem 1 and Theorem 3, in which no off-path continuation equilibria are needed. It also shows that the extended-assessment conditions (an all-set CPS that is induced by the sender's strategy) can be met.
--
--   **Formalization Note.** $p=\delta_0$ is `PMF.pure 0`. The CPS is an all-set conditional law on plays, as in `IsPEBE`.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1: special case p = δ_0 of Footnote 10 (p. 10, PDF 11) and Theorem 1(1) (pp. 9-10); commitment benchmark (1) p. 8 and the remark on known types, p. 16 (PDF 17); PEBE per Appendix A, Definition 3, pp. 20-21

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure
theorem pebe_exists_no_additional {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (σstar : ProbabilityMeasure (Belief Θ))
    (hA2 : E.IsUniqueOptimal σstar) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E (PMF.pure 0) σs α ν ∧ senderPayoff E (PMF.pure 0) σs α = E.Vbar := by sorry
end SelectiveDisclosure
