-- Prove2me | Theorems.hex_41.hex_0e.Thm_SelectiveDisclosure_exists_optimal
-- name    : SelectiveDisclosure.exists_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:52:11.025795+00:00
-- url     : https://prove2.me/theorems/410edcba-fbdf-53db-aaf6-31ae05666221
-- title:
--   An optimal experiment exists
-- statement:
--   Let $(\Theta,A,\pi_0,u^s,u^r)$ be an environment with finitely many states and finitely many (at least one) receiver actions. Write $\bar u(\pi)=\max_{a\in A^*(\pi)}u^s(a)$ for the sender's payoff at belief $\pi$ when the receiver breaks ties in the sender's favour. The commitment value is
--
--   $$
--   \overline V(\pi_0)=\sup\Big\{\,\mathbb E_{\pi\sim\sigma}\,\bar u(\pi)\;:\;\sigma\in\Delta(\Delta(\Theta)),\ \mathbb E_{\pi\sim\sigma}[\pi]=\pi_0\Big\}.
--   $$
--
--   The supremum is attained: there is a Bayes-plausible distribution of posteriors $\sigma$ with $\mathbb E_{\sigma}\bar u=\overline V(\pi_0)$, i.e. an **optimal experiment** exists.
--
--   This is the existence part of the commitment benchmark (the concavification of $\bar u$ is attained). The source assumes it at the prior via Assumption 2 (a unique optimal experiment). Existence arguments that build continuation equilibria after deviations need it at arbitrary interim beliefs. Since the environment's prior is arbitrary here, it applies at every belief with full support.
--
--   **Formalization Note.** `E.IsOptimal σ` means `E.BayesPlausible σ ∧ E.expUBar σ = E.Vbar`, with `Vbar` defined as a real supremum.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3, eq. (1) (p. 8): the commitment value V-bar; cf. Kamenica-Gentzkow (2011) existence of an optimal signal

import Mathlib
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

theorem exists_optimal {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) : ∃ σ : MeasureTheory.ProbabilityMeasure (Belief Θ), E.IsOptimal σ := by sorry

end SelectiveDisclosure
