-- Prove2me | solution 1 for GlobalTheory.LTLog.log_subst_lubinTateHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:56.335751+00:00
-- url     : https://prove2.me/submissions/bb912336-e579-4080-ae8b-a143b28b0fdf

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LTLog_constantCoeff_log
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_LTLog_coeff_one_log
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_LTLog_isLift_log
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LTLog_log_subst_self
import Theorems.hex_c1.hex_1c.Thm_GlobalTheory_LTLog_constantCoeff_map_eq_zero
import Theorems.hex_d1.hex_38.Thm_GlobalTheory_LTLog_isLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution (a : A) :
    PowerSeries.subst (PowerSeries.map (algebraMap A K) (lubinTateHom hπ hf hg a).toPowerSeries)
        (log K hπ hf) = PowerSeries.C (algebraMap A K a) * log K hπ hg := by
  have hf0 := constantCoeff_map_eq_zero K hf.constantCoeff_eq_zero
  have hg0 := constantCoeff_map_eq_zero K hg.constantCoeff_eq_zero
  have h1 := (isLift_log K hπ hf).comp hf0 hg0 (fun _ =>
    isLift_map K hg.constantCoeff_eq_zero (isLubinTateLift_lubinTateHom hπ hf hg a))
  have hℓ : constantCoeff (σ := Unit)
      (PowerSeries.C (algebraMap A K a) * PowerSeries.X : PowerSeries K) = 0 := by
    change PowerSeries.constantCoeff _ = 0
    simp
  refine (existsUnique_eigen K hπ hg (σ := Unit) hℓ).unique ⟨?_, h1.2.2⟩ ⟨?_, ?_⟩
  · have h2 := h1.2.1
    rw [← PowerSeries.subst_def, ← PowerSeries.subst_def, PowerSeries.subst_X] at h2
    · have e : map (algebraMap A K) (PowerSeries.C a * PowerSeries.X : PowerSeries A) =
          (PowerSeries.C (algebraMap A K a) * PowerSeries.X : PowerSeries K) := by
        change PowerSeries.map _ _ = _
        simp
      rw [e] at h2
      exact h2
    · refine PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_map_eq_zero K ?_)
      simp
  · refine two_le_order_sub_C_mul_X ?_ ?_
    · simp [constantCoeff_log]
    · simp [coeff_one_log]
  · have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
    rw [subst_substEach_unit, powerSeries_subst_C_mul_X, PowerSeries.subst_mul hs,
      log_subst_self, PowerSeries.subst_C]
    · change PowerSeries.C _ * _ = PowerSeries.C _ * _
      exact mul_left_comm _ _ _
    · refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
      simp [constantCoeff_log]
end GlobalTheory.LTLog
