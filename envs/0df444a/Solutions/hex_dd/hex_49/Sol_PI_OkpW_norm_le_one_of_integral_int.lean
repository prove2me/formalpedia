-- Prove2me | solution 1 for PI.OkpW.norm_le_one_of_integral_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:29.71738+00:00
-- url     : https://prove2.me/submissions/de15163a-c413-4505-97c3-e9baa52d1193

import Mathlib
import Definitions.hex_90.hex_c3.Def_Formalism_PeriodIntegrals_OkpInert
import Definitions.hex_a7.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_NormLeOneOfIntegralInt
import Theorems.hex_77.hex_61.Thm_PI_OkpW_norm_le_one_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open PI PI.OkpW
namespace PI.OkpW
theorem _root_.solution {F : Type*} [NormedField F] [IsUltrametricDist F] [Algebra ℤ F]
    (δ : F) (h : IsIntegral ℤ δ) : ‖δ‖ ≤ 1 :=
  norm_le_one_of_integral (fun n => by
    rw [eq_intCast (algebraMap ℤ F) n]; exact IsUltrametricDist.norm_intCast_le_one F n) δ h
end PI.OkpW
