-- Prove2me | Theorems.hex_04.hex_b8.Thm_RobustTechReg_dualRobust_noInfo_lstar
-- name    : RobustTechReg.dualRobust_noInfo_lstar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:27:22.588105+00:00
-- url     : https://prove2.me/theorems/04b8c7a1-d20c-5bde-8299-645b0410549d
-- title:
--   Under a dually-robust mechanism, an agent with the principal's information stops at $\bar\ell$
-- statement:
--   Let $\bar\ell$ be the principal's direct-experimentation level: the largest solution of $\sup_\ell\mathbb E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels. Assume this solution is almost surely unique. Let $\varphi\in\Phi$ be dually robust, i.e. $\varphi$ solves (D). Then for every agent preference $U\in\mathcal U$, an agent whose learning process is the principal's own ($\mathcal F=\mathcal G$, no extra information) stops at $\bar\ell$:
--
--   $$
--   \ell^*(\varphi,\mathcal G,U)=\bar\ell\quad\text{almost surely.}
--   $$
--
--   The argument has three steps.
--
--   1. By Theorem 1 the sandbox guarantees $\mathbb E[V(\mu_{\bar\ell},\bar\ell)]$.
--   2. Hence dual robustness forces $\mathbb E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal G,U))]\ge\mathbb E[V(\mu_{\bar\ell},\bar\ell)]$.
--   3. Since $\ell^*(\varphi,\mathcal G,U)$ is a $\mathcal G$-stopping level, it is then a solution of the direct-experimentation problem, and uniqueness identifies it with $\bar\ell$.
--
--   This observation is used repeatedly in Appendix A.4 (Lemmas 3 and 5) to pin down the behaviour of dually-robust mechanisms.
--
--   **Formalization Note** `⟨S.G, S.G_rc, fun _ => le_rfl⟩` is the learning process $\mathcal F=\mathcal G$; dual robustness is `SolvesD_v2` (the class $\Phi$ of `InPhi_v2`).
-- source:
--   Koh and Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, proof of Lemma 5, Step 2, pp. 59-60 ("if φ ∈ Φ* then the agent's latest optimal stopping level ℓ*(φ,G,U) under no extra information (G = F) must be equal to ℓ almost surely"); also proof of Lemma 3, p. 55

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

theorem dualRobust_noInfo_lstar {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (ℓ : Ω → L.Lvl) (hℓ : IsLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ ℓ) :
    ℓ =ᵐ[M.P] ℓbar := by sorry

end RobustTechReg
