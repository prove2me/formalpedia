-- Prove2me | solution 1 for PI.WHw.highest_weight_in_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:10.305418+00:00
-- url     : https://prove2.me/submissions/32fc9c7c-f7ad-41c3-b381-90b13887946b

import Definitions.hex_7a.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ClosedEqNablaC
import Definitions.hex_be.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_BCRowGenMonomial
import Definitions.hex_4f.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ConstructionB
import Theorems.hex_77.hex_c2.Thm_Formalism_GradedWeylDivisibility_hwLine
import Theorems.hex_c7.hex_22.Thm_PI_WHw_bC_exists_killed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WHw
open Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.REAL MvPolynomial
namespace PI.WHw
theorem _root_.solution : HWInClosedC := by
  intro r n hn ν hν M hMle hM hne
  obtain ⟨v, hvM, hv0, hkill⟩ := bC_exists_killed M hM hne
  obtain ⟨c, hc⟩ := hwLine ℂ r n hn ν hν v (hMle hvM) hkill
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hv0
    rw [hc, zero_smul]
  have h1 : hw ℂ hn ν = c⁻¹ • v := by rw [hc, inv_smul_smul₀ hc0]
  rw [h1]
  exact M.smul_mem _ hvM
end PI.WHw
