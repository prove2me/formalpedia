-- Prove2me | Theorems.hex_13.hex_c2.Thm_RobustTechReg_corollary1_stop_infinite_v2
-- name    : RobustTechReg.corollary1_stop_infinite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:27:12.162115+00:00
-- url     : https://prove2.me/theorems/13c2188d-b2a7-59c9-88a7-d7bddcfc1b34
-- title:
--   Corollary 1 (hard limit) for $\mathcal G$-stopping levels, continuum $\mathcal L$
-- statement:
--   This is the hard-limit part of Corollary 1 of the source, for $\mathcal G$-stopping levels and an infinite (continuum) technology space.
--
--   Let $\mathcal L$ be infinite and $0<\mu_{0-}<1$. Let $\bar\ell$ be the latest solution of the principal's optimal stopping problem, and assume this solution is unique. Let $\varphi$ be a dually-robust mechanism without infinite subsidies. Then every $\mathcal G$-stopping level $s$ satisfies
--   $$
--   \varphi_s=+\infty\qquad\text{almost surely on } \{s>\bar\ell\}.
--   $$
--
--   In the source (pp. 57–58), Lemmas 4–5 give this for $\mathcal G$-adapted levels ("for any $\mathcal G$-adapted stopping level $\ell$ for which $\ell>\bar\ell$ … $\varphi_\ell=+\infty$"). It is then transferred to the whole path by the début $\hat\ell$. That transfer is proved separately as [pathwise_of_stopLevels](p2m:theorem/b56db36e-be62-5ffd-945b-57192a1d31f6), which reduces [the pathwise corollary](p2m:theorem/ebf9c4c2-7df9-5deb-807b-1cf62362ea99) to the present statement. The finite-$\mathcal L$ analogue of this statement is proved inside [corollary1_finite_v2](p2m:theorem/e64d6cf8-7786-55bb-ac87-2227511f4561).
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix, pp. 57-58 (Lemma 4 and the paragraph 'Lemma 5 shows that any dually-robust mechanism φ must be such that for any G-adapted stopping level ℓ ...'), Corollary 1.

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem corollary1_stop_infinite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (s : Ω → L.Lvl) (hs : IsStopLevel S.G s) :
    ∀ᵐ ω ∂M.P, ℓbar ω < s ω → φ (s ω) ω = ⊤ := by sorry
end RobustTechReg
