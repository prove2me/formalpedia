-- Prove2me | solution 1 for UnitaryProducts.PaperProof.jump_average_endpoint_errors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:19.509688+00:00
-- url     : https://prove2.me/submissions/78b91e8c-1a16-4c62-9123-0a2038057f9e

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution {f : ℝ → E} {a b h : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f t - f s‖ ≤ h * |t - s|) :
    ‖f b - (1 / (b - a)) • (∫ s in a..b, f s)‖ ≤ h * (b - a) / 2 ∧
    ‖(1 / (b - a)) • (∫ s in a..b, f s) - f a‖ ≤ h * (b - a) / 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hi : IntervalIntegrable f volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hright : f b - (1 / (b - a)) • (∫ s in a..b, f s) =
      (1 / (b - a)) • (∫ s in a..b, f b - f s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_sub, smul_smul, one_div_mul_cancel hlen.ne', one_smul]
  have hleft : (1 / (b - a)) • (∫ s in a..b, f s) - f a =
      (1 / (b - a)) • (∫ s in a..b, f s - f a) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, smul_smul, one_div_mul_cancel hlen.ne', one_smul]
  have hrightint : (∫ s in a..b, h * (b - s)) = h * (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s) b]
    simp [integral_id, mul_div_assoc]
  have hleftint : (∫ s in a..b, h * (s - a)) = h * (b - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s) a]
    simp [integral_id, mul_div_assoc]
  have hrightbound : ‖∫ s in a..b, f b - f s‖ ≤ h * (b - a) ^ 2 / 2 := by
    rw [← hrightint]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le
    · exact Filter.Eventually.of_forall fun s hs ↦ by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hs.2)] using
          hlip s ⟨hs.1.le, hs.2⟩ b ⟨hab.le, le_rfl⟩
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b
  have hleftbound : ‖∫ s in a..b, f s - f a‖ ≤ h * (b - a) ^ 2 / 2 := by
    rw [← hleftint]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le
    · exact Filter.Eventually.of_forall fun s hs ↦ by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1.le)] using
          hlip a ⟨le_rfl, hab.le⟩ s ⟨hs.1.le, hs.2⟩
    · exact (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
  constructor
  · rw [hright, norm_smul_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hrightbound (by positivity)).trans_eq
      (by field_simp)
  · rw [hleft, norm_smul_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hleftbound (by positivity)).trans_eq
      (by field_simp)
end UnitaryProducts.PaperProof
