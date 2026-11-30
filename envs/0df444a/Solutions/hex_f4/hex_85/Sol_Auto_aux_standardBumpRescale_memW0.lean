-- Prove2me | solution 1 for Auto.aux_standardBumpRescale_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:07:06.741404+00:00
-- url     : https://prove2.me/submissions/dd2b2e7e-3309-4287-81c1-4afeec2609bd

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
public import Theorems.hex_0e.hex_89.Thm_Auto_aux_memW0_of_quadratic_decay
public import Theorems.hex_da.hex_42.Thm_Auto_aux_standardBumpFinite_tendstoUniformly
public import Theorems.hex_a7.hex_e7.Thm_Auto_aux_standardBump_abs_le_majorant


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {t : ℝ} (ht : 0 < t) :
    MemW0 (standardBumpRescale t) := by
  have hcont₀ : Continuous standardBump :=
    aux_standardBumpFinite_tendstoUniformly.continuous
      (Filter.Frequently.of_forall fun n => aux_continuous_standardBumpFinite n)
  have hcont : Continuous (standardBumpRescale t) := by
    unfold standardBumpRescale
    fun_prop
  have hcomplex : MemW0 (fun x : ℝ => (standardBumpRescale t x : ℂ)) := by
    apply aux_memW0_of_quadratic_decay (12 * (t + t⁻¹)) (by positivity)
    · exact Complex.continuous_ofReal.comp hcont
    · intro x
      have htinv : 0 < t⁻¹ := inv_pos.mpr ht
      have hden₁ : 0 < 1 + x ^ 2 := by positivity
      have hden₂ : 0 < 1 + (t⁻¹ * x) ^ 2 := by positivity
      have hcubic : 0 ≤ (t⁻¹) ^ 3 * x ^ 2 :=
        mul_nonneg (pow_nonneg htinv.le _) (sq_nonneg x)
      have hscale : t * (t⁻¹) ^ 2 = t⁻¹ := by
        field_simp
      have hbase : t⁻¹ * (1 + x ^ 2) ≤
          (t + t⁻¹) * (1 + (t⁻¹ * x) ^ 2) := by
        calc
          t⁻¹ * (1 + x ^ 2) = t⁻¹ + t⁻¹ * x ^ 2 := by ring
          _ ≤ (t⁻¹ + t⁻¹ * x ^ 2) + (t + (t⁻¹) ^ 3 * x ^ 2) :=
            le_add_of_nonneg_right (add_nonneg ht.le hcubic)
          _ = (t + t⁻¹) * (1 + (t⁻¹ * x) ^ 2) := by
            calc
              (t⁻¹ + t⁻¹ * x ^ 2) + (t + (t⁻¹) ^ 3 * x ^ 2) =
                  t + t⁻¹ + (t * (t⁻¹) ^ 2) * x ^ 2 + (t⁻¹) ^ 3 * x ^ 2 := by
                    rw [hscale]
                    ring
              _ = (t + t⁻¹) * (1 + (t⁻¹ * x) ^ 2) := by ring
      have hfrac : t⁻¹ * (1 + (t⁻¹ * x) ^ 2)⁻¹ ≤
          (t + t⁻¹) * (1 + x ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ hden₂ hden₁).mpr hbase
      rw [standardBumpRescale, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos htinv]
      calc
        t⁻¹ * |standardBump (t⁻¹ * x)| ≤
            t⁻¹ * (12 * (1 + (t⁻¹ * x) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (aux_standardBump_abs_le_majorant _) htinv.le
        _ = 12 * (t⁻¹ * (1 + (t⁻¹ * x) ^ 2)⁻¹) := by ring
        _ ≤ 12 * ((t + t⁻¹) * (1 + x ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hfrac (by norm_num)
        _ = 12 * (t + t⁻¹) * (1 + x ^ 2)⁻¹ := by ring
  refine ⟨hcont, ?_⟩
  have hEnvelope : wienerEnvelope (standardBumpRescale t) 1 =
      wienerEnvelope (fun x : ℝ => (standardBumpRescale t x : ℂ)) 1 := by
    funext x
    simp [wienerEnvelope, Real.norm_eq_abs]
  rw [hEnvelope]
  exact hcomplex.2
end Auto
