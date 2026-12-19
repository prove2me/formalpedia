-- Prove2me | Theorems.hex_09.hex_00.Thm_SelectiveDisclosure_contValueExp_le_hist_bound
-- name    : SelectiveDisclosure.contValueExp_le_hist_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:17:28.720813+00:00
-- url     : https://prove2.me/theorems/090043e3-b991-5dab-a15f-9314ebf856e1
-- title:
--   History-indexed continuation bound
-- statement:
--   Let $\Theta$ be a finite state set and fix a receiver strategy $\alpha$. For a sender of type $t$ at the experimenting information set with history $h$ (so $|h| \le t+1$), let $b\in\Delta(\Theta)$ be a belief whose support is consistent with $h$, and write $V_{\sigma}(t,h;b)$ for the expected continuation payoff of the sender strategy $\sigma$ (the expectation, under $b$, of the receiver's value $\sum_a \alpha(h')(a)\,u^s(a)$ at the receiver set $h'$ finally disclosed). For an extension $\mathrm{ext}$ of $h$, let $b_{\mathrm{ext}}$ be the posterior obtained from $b$ by Bayes' rule along the experiment–outcome pairs of $\mathrm{ext}$.
--
--   Let $G(h',\mu)$ be a function of a history and a belief such that
--
--   1. $G$ is bounded on $\mathrm{Hist}\times\Delta(\Theta)$;
--   2. (**supermartingale**) for every history $h'$ extending $h$ with $|h'| < t+1$, every belief $\mu$ and every experiment $e$,
--   $$
--   \sum_{s} P_\mu(s\mid e)\; G\big(h' \cdot (e,s),\ \mu_{e,s}\big) \;\le\; G(h',\mu),
--   $$
--   where $P_\mu(s\mid e)=\sum_\theta \mu(\theta)e(s\mid\theta)$ and $\mu_{e,s}$ is the Bayesian posterior;
--   3. (**terminal bound**) for every extension $\mathrm{ext}$ with $|h\cdot\mathrm{ext}|\le t+1$ consistent with some state in the support of $b$, and every disclosure $D$, the receiver's value at the disclosed set satisfies $\mathrm{value}\big(\mathrm{disclosed}(h\cdot\mathrm{ext},D)\big)\le G(h\cdot\mathrm{ext},\,b_{\mathrm{ext}})$.
--
--   Then for every sender strategy $\sigma$,
--   $$
--   V_{\sigma}(t,h;b)\;\le\;G(h,b).
--   $$
--
--   This extends the belief-level bound (where $G$ depends only on the belief) to bounds that also depend on the history, such as the number of slots left or how many uninformative "certification" experiments have been run. It is the tool for sender sequential rationality in the certification equilibria used for Theorem 3.
--
--   **Formalization Note** The posterior along an extension is written as a left fold of the one-step update `postOf`.
-- source:
--   Dai--Fudenberg--Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Appendix A (Definition 3, sender sequential rationality, pp. 20-21) and Appendix G (proof of Theorem 3, p. 30-33); auxiliary tool

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

/-- **History-indexed continuation bound.** If `G h μ` is bounded, is a supermartingale under one
step of Bayesian updating at every extension of `h` that still has an experiment slot, and bounds
every reachable receiver value at the posterior, then every sender strategy's continuation value
at `(t, h)` under the belief `b` is at most `G h b`. -/
theorem contValueExp_le_hist_bound {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ)
    (t : ℕ) (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb : b ∈ stdSimplex ℝ Θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0)
    (G : Hist Θ → (Θ → ℝ) → ℝ) (CG : ℝ) (hGb : ∀ h', ∀ μ ∈ stdSimplex ℝ Θ, |G h' μ| ≤ CG)
    (hG : ∀ h', h <+: h' → h'.length < t + 1 → ∀ μ ∈ stdSimplex ℝ Θ, ∀ e : Experiment Θ,
      ∑' s, (∑ θ, μ θ * (e θ s).toReal) * G (h' ++ [(e, s)]) (postOf μ e s) ≤ G h' μ)
    (hterm : ∀ (ext : Hist Θ) (D : Finset ℕ), (h ++ ext).length ≤ t + 1 →
      (∃ θ, b θ ≠ 0 ∧ ∀ x ∈ h ++ ext, x.1 θ x.2 ≠ 0) →
      ext.foldl (fun μ x => postOf μ x.1 x.2) b ∈ stdSimplex ℝ Θ →
      recvValue E α (disclosed (h ++ ext) D) ≤
        G (h ++ ext) (ext.foldl (fun μ x => postOf μ x.1 x.2) b)) :
    contValueExp E σs α t h b ≤ G h b := by sorry

end SelectiveDisclosure
