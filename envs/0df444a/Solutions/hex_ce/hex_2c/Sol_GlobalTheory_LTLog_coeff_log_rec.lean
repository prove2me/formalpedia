-- Prove2me | solution 1 for GlobalTheory.LTLog.coeff_log_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:41:37.937275+00:00
-- url     : https://prove2.me/submissions/d1834fa5-83b3-496d-bce6-8f57752ca1e5

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LTLog_log_subst_self
import Theorems.hex_c1.hex_1c.Thm_GlobalTheory_LTLog_constantCoeff_map_eq_zero
import Theorems.hex_b5.hex_5b.Thm_GlobalTheory_LTLog_coeff_pow_of_lt
import Theorems.hex_a4.hex_98.Thm_GlobalTheory_LTLog_coeff_pow_self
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
omit [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution (k : ℕ) :
    (algebraMap A K π - algebraMap A K π ^ k) * PowerSeries.coeff k (log K hπ hf) =
      ∑ m ∈ Finset.range k, PowerSeries.coeff m (log K hπ hf) *
        algebraMap A K (PowerSeries.coeff k (f ^ m)) := by
  have hf0 := constantCoeff_map_eq_zero K hf.constantCoeff_eq_zero
  have h := congrArg (PowerSeries.coeff k) (log_subst_self K hπ hf)
  rw [PowerSeries.coeff_C_mul,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hf0),
    finsum_eq_sum_of_support_subset (s := Finset.range (k + 1)), Finset.sum_range_succ,
    coeff_pow_self hf0, PowerSeries.coeff_map, hf.coeff_one] at h
  · simp only [smul_eq_mul, ← map_pow, PowerSeries.coeff_map] at h
    rw [← map_pow]
    linear_combination -h
  · intro m hm
    rw [Function.mem_support] at hm
    by_contra hc
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hc
    exact hm (by rw [coeff_pow_of_lt hf0 (by omega), smul_zero])
end GlobalTheory.LTLog
