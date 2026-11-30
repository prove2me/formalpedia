-- Prove2me | solution 1 for GlobalTheory.LTLog.isLift_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:47:28.483108+00:00
-- url     : https://prove2.me/submissions/1a81045c-6bc2-4eda-928e-305addb36396

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_fa.hex_0c.Thm_GlobalTheory_LTLog_log_spec
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LTLog_constantCoeff_log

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
namespace GlobalTheory.LTLog
theorem _root_.solution : IsLubinTateLift (PowerSeries.C (algebraMap A K π) * PowerSeries.X)
    (PowerSeries.map (algebraMap A K) f) (PowerSeries.X : PowerSeries K) (log K hπ hf) :=
  ⟨constantCoeff_log K hπ hf, (log_spec K hπ hf).1, (log_spec K hπ hf).2⟩
end GlobalTheory.LTLog
