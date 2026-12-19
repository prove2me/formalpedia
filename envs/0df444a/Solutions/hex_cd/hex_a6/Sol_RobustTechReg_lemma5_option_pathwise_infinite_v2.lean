-- Prove2me | solution 1 for RobustTechReg.lemma5_option_pathwise_infinite_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:31:36.227069+00:00
-- url     : https://prove2.me/submissions/997468e9-d097-4ba5-9f9c-f39ef3415573

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
import Theorems.hex_5f.hex_ae.Thm_RobustTechReg_pathwise_le_of_stopLevels
import Theorems.hex_57.hex_15.Thm_RobustTechReg_lemma5_option_stop_infinite_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hinf : ¬ L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ)
    (hnt : ¬ ∀ᵐ ω ∂M.P, ((ℓbar ω : L.Lvl) : ℝ) = L.top) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, l ≤ ℓbar ω → φ (ℓbar ω) ω ≤ φ l ω := by
  haveI := M.isProb
  exact pathwise_le_of_stopLevels hinf S.G S.G_rc M.P ℓbar hℓbar.1.1 φ hφ.1.2.1 hφ.1.1.2.1
    (fun ℓ hℓ hle => lemma5_option_stop_infinite_v2 S ℓbar hℓbar huniq hinf hp0 hp1 φ hφ hninf hnt
      ℓ hℓ hle)
