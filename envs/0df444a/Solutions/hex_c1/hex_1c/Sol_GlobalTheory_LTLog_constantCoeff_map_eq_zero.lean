-- Prove2me | solution 1 for GlobalTheory.LTLog.constantCoeff_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:21.697577+00:00
-- url     : https://prove2.me/submissions/9ad6521a-e71f-4252-8a22-423d807b1d43

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
omit [IsDomain A] [IsDiscreteValuationRing A] [FaithfulSMul A K]
namespace GlobalTheory.LTLog
theorem _root_.solution {u : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (PowerSeries.map (algebraMap A K) u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_zero]
end GlobalTheory.LTLog
