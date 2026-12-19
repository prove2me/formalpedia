-- Prove2me | Theorems.hex_2f.hex_9b.Thm_RobustTechReg_corollary1_limit_v2
-- name    : RobustTechReg.corollary1_limit_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:30.76399+00:00
-- url     : https://prove2.me/theorems/2f9b69ce-a3f7-5533-b420-a0646a232934
-- title:
--   Corollary 1 (hard limit): $\varphi_l=+\infty$ for all $l>\bar\ell$, general $\mathcal L$
-- statement:
--   This is the hard-limit part of Corollary 1 of the source, for an arbitrary technology space.
--
--   Let the prior satisfy $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, and assume the principal's optimal stopping level is unique. Let $\varphi$ be a dually-robust mechanism without infinite subsidies. Then $\varphi$ prohibits every level beyond $\bar\ell$, path by path:
--
--   $$
--   P\big(\varphi_l=+\infty\ \text{for every } l\in\mathcal L \text{ with } l>\bar\ell\big)=1 .
--   $$
--
--   In the source this follows from Lemma 4 (necessity of the limit at $\mathcal G$-stopping levels) via the début $\hat\ell=\inf\{l>\bar\ell:\varphi_l<+\infty\}\wedge L$. It yields Corollary 1's conclusion $\ell^*(\varphi,\mathcal F,U)\le\bar\ell$ a.s. for every learning process and preference.
--
--   **Formalization Note** The finite-$\mathcal L$ case is [proved](p2m:theorem/e64d6cf8-7786-55bb-ac87-2227511f4561). Dual robustness is `SolvesD_v2`, the absence of infinite subsidies is `NoInfSubsidy`, $\bar\ell$ is `IsLBar`, and uniqueness is `UniquePrincipalOpt`.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, p. 58, Corollary 1 (argument on pp. 57–58)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem corollary1_limit_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by sorry
end RobustTechReg
