-- Prove2me | Theorems.hex_0b.hex_98.Thm_RobustTechReg_lemma8_weak_dominance
-- name    : RobustTechReg.lemma8_weak_dominance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:44:10.537725+00:00
-- url     : https://prove2.me/theorems/0b98348a-99e4-5129-a6b0-1be628e74ea0
-- title:
--   Lemma 8 (weak dominance): a decreasing mechanism with the hard limit is weakly dominated by the sandbox
-- statement:
--   This is the weak-dominance part of Lemma 8: a mechanism that imposes the hard limit $\bar\ell$ and whose transfers decrease up to $\bar\ell$ is never better for the principal than the adaptive sandbox $\varphi^*=\varphi^*(\bar\ell)$.
--
--   Let $\bar\ell$ be a $\mathcal G$-stopping level and let $\varphi^*_s=0$ for $s\le\bar\ell$ and $\varphi^*_s=+\infty$ for $s>\bar\ell$. Let $\varphi\in\Phi$ be a mechanism such that, almost surely,
--
--   1. $\varphi_l=+\infty$ for every level $l>\bar\ell$ (the hard limit);
--   2. $\varphi_b\le\varphi_a$ whenever $a\le b\le\bar\ell$ (transfers decrease up to the limit);
--   3. $\varphi_{\bar\ell}$ is finite.
--
--   Then for every agent learning process $\mathcal F\in\mathbb F$ and every agent preference $U\in\mathcal U$,
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*(\varphi,\mathcal F,U)},\ell^*(\varphi,\mathcal F,U))\big]\;\le\;\mathbb E\big[V(\mu_{\ell^*(\varphi^*,\mathcal F,U)},\ell^*(\varphi^*,\mathcal F,U))\big],
--   $$
--
--   where $\ell^*(\cdot,\mathcal F,U)$ is the agent's largest optimal stopping level and $\mu_\ell=\mathbb E[\theta\mid\mathcal F_\ell]$ is the agent's belief.
--
--   In the paper, Lemma 8 is stated for $\varphi\in\Phi^*$ that is decreasing up to $\bar\ell$; the hard limit (item 1) is then supplied by Proposition 1 / Corollary 1, and Step 1 of the proof of Theorem 2 reduces the dominance claim of Theorem 2 to this lemma. Here the limit and the finiteness at $\bar\ell$ are stated as explicit hypotheses, so the lemma is a self-contained comparison of outcomes.
--
--   **Formalization Note** The decrease is stated path by path for all levels (`hdec`), which is what the proof uses; `outcome S F u φ` is the principal's payoff $\mathbb E[V(\mu_{\ell^*},\ell^*)]$ at the agent's largest optimal stopping level.
-- source:
--   Koh and Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.5, Lemma 8 and its proof, pp. 63-64

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

theorem lemma8_weak_dominance {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsStopLevel S.G ℓbar)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (F : Learning S) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v) :
    outcome S F u φ ≤ outcome S F u (sandbox ℓbar) := by sorry

end RobustTechReg
