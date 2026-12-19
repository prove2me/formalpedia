-- Prove2me | Theorems.hex_35.hex_14.Thm_RobustTechReg_theorem2_dominance_finite_v2
-- name    : RobustTechReg.theorem2_dominance_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:47:23.352069+00:00
-- url     : https://prove2.me/theorems/35149340-88a8-5526-896e-58b46b088c84
-- title:
--   Theorem 2 (second part, finite $L$): $\varphi^*$ dominates other regular dually-robust mechanisms
-- statement:
--   Second half of Theorem 2 for a finite technology space.
--
--   Let $L$ be finite, let both states have positive prior probability ($0<p<1$), let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem, and assume $\bar\ell<\bar L:=\max L$ almost surely. Let $\varphi$ be a mechanism such that:
--
--   1. $\varphi$ is dually-robust;
--   2. $\varphi$ gives no infinite subsidy ($\varphi_s>-\infty$);
--   3. $\varphi$ is regular, i.e. almost every path $l\mapsto\varphi_l$ is single-peaked or single-dipped;
--   4. $\varphi$ is not equivalent to the adaptive sandbox $\varphi^*$.
--
--   Then $\varphi^*$ dominates $\varphi$: for every learning process $F$ and agent preference $U$,
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*(\varphi,F,U)},\ell^*(\varphi,F,U))\big]\le\mathbb E\big[V(\mu_{\ell^*(\varphi^*,F,U)},\ell^*(\varphi^*,F,U))\big],
--   $$
--
--   with strict inequality for some $(F,U)$.
--
--   This is Step 1 of the proof of Theorem 2 (Appendix A.5). By Proposition 1 (hard limit and option, proved for finite $L$), $\varphi_l=+\infty$ for $l>\bar\ell$ and $\varphi_l\ge\varphi_{\bar\ell}$ for $l\le\bar\ell$. Since $\varphi_{\bar\ell}<\infty=\varphi_{\bar L}$, regularity forces $\varphi$ to be nonincreasing up to $\bar\ell$, and Lemma 8 then gives the dominance.
--
--   **Formalization Note** Dominance is `Dominates` (weak inequality for all $(F,U)$, strict for some), and equivalence is `EquivMech`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2 (p. 21), proof Step 1 in Appendix A.5 (p. 65), using Lemma 8 (p. 63) and Proposition 1

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_dominance_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (hlt : ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) < L.top)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hreg : IsRegular S φ) (hneq : ¬ EquivMech S φ (sandbox ℓbar)) :
    Dominates S (sandbox ℓbar) φ := by sorry
end RobustTechReg
