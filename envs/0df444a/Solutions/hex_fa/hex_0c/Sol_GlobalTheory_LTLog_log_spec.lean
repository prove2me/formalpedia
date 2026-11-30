-- Prove2me | solution 1 for GlobalTheory.LTLog.log_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:00.795025+00:00
-- url     : https://prove2.me/submissions/3ea4c666-d7c3-4318-993f-3ff1bbb02f29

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
namespace GlobalTheory.LTLog
theorem _root_.solution : (2 : ℕ∞) ≤ order ((log K hπ hf - PowerSeries.X : PowerSeries K) :
      MvPowerSeries Unit K) ∧
    PowerSeries.subst (log K hπ hf) (PowerSeries.C (algebraMap A K π) * PowerSeries.X) =
      subst (substEach (PowerSeries.map (algebraMap A K) f)) (log K hπ hf) :=
  (existsUnique_eigen K hπ hf (σ := Unit) (ℓ := (PowerSeries.X : PowerSeries K))
    PowerSeries.constantCoeff_X).exists.choose_spec
end GlobalTheory.LTLog
