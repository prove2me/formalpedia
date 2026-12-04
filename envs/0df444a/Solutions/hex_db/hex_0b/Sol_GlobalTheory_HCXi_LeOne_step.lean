-- Prove2me | solution 1 for GlobalTheory.HCXi.LeOne.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:06:55.384773+00:00
-- url     : https://prove2.me/submissions/85c7d78a-6164-4d18-99e8-72d1b1ad6d89

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_GramPositiveVolumeContinuous
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_BlockEmbConjTranspose
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsCompactHaarMeasure
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Definitions.hex_f0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursionStatement
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_HCXi_LeOne_gv_mul
import Theorems.hex_1f.hex_c6.Thm_GlobalTheory_HCXi_LeOne_meas_v
import Theorems.hex_83.hex_c6.Thm_GlobalTheory_HCXi_LeOne_cont_of
import Theorems.hex_c7.hex_14.Thm_GlobalTheory_HCXi_LeOne_cont_lev
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_HCXi_LeOne_sqLen_nonneg
import Theorems.hex_c1.hex_a3.Thm_GlobalTheory_HCXi_LeOne_col_facts
import Theorems.hex_db.hex_cc.Thm_GlobalTheory_HCXi_LeOne_sq_rpow
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_HCXi_ConeOne_sqLen_nonneg
import Theorems.hex_42.hex_81.Thm_GlobalTheory_HCXi_ConeZero_sqLen_nonneg
import Theorems.hex_ab.hex_1b.Thm_GlobalTheory_HCXi_Poisson_poisson_integral
import Theorems.hex_65.hex_d4.Thm_GlobalTheory_HCXi_blockEmb_mem_Kset
import Theorems.hex_19.hex_b8.Thm_GlobalTheory_HCXi_exists_isKMeas
import Theorems.hex_d0.hex_b1.Thm_GlobalTheory_T_half_volume_levi_recursion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.LeOne
namespace GlobalTheory.HCXi.LeOne
theorem _root_.solution (k r' : ℕ) (hk : 1 ≤ k)
    (ih : ∀ μ : Measure (Mt k r'), IsKMeas k r' μ → ∀ g ∈ GV k r',
      (∫⁻ κ : Mt k r', ENNReal.ofReal (vHalf k r' (g * Matrix.of κ)) ^ 2 ∂μ) = 1)
    (μK : Measure (Mt k (1 + r'))) (hμ : IsKMeas k (1 + r') μK) (g : Mat k (1 + r')) (hg : g ∈ GV k (1 + r')) :
    (∫⁻ κ : Mt k (1 + r'), ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ)) ^ 2 ∂μK) = 1 := by
  obtain ⟨μ₁, hμ₁⟩ := GlobalTheory.HCXi.exists_isKMeas k r'
  have : IsProbabilityMeasure μK := ⟨hμ.2⟩
  have : IsProbabilityMeasure μ₁ := ⟨hμ₁.2⟩
  have hae : ∀ᵐ κ ∂μK, (Matrix.of κ : Mat k (1 + r')) ∈ Kset k (1 + r') := hμ.1.conc
  have hae₁ : ∀ᵐ y ∂μ₁, (Matrix.of y : Mat k r') ∈ Kset k r' := hμ₁.1.conc
  have hm : Measurable fun κ : Mt k (1 + r') => ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ)) ^ 2 :=
    meas_v hk (continuous_const.matrix_mul cont_of)
  have hm2 : Measurable fun q : Mt k r' × Mt k (1 + r') =>
      ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of q.2 * ιLev k 1 r' (Matrix.of q.1))) ^ 2 :=
    meas_v hk ((continuous_const.matrix_mul (cont_of.comp continuous_snd)).matrix_mul
      ((cont_lev k 1 r').comp (cont_of.comp continuous_fst)))
  have hsw := lintegral_lintegral_swap (μ := μ₁) (ν := μK)
    (f := fun (y : Mt k r') (κ : Mt k (1 + r')) =>
      ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ * ιLev k 1 r' (Matrix.of y))) ^ 2) hm2.aemeasurable
  have he : fvec k (1 + r') (isoVec k (1 + r')) ⟨0, Nat.succ_pos _⟩ = e0 k r' := by
    unfold fvec
    rw [dif_pos (show (0 : ℕ) < 1 + r' by omega)]
    rfl
  obtain ⟨h1, h2⟩ := col_facts k (1 + r') hk ⟨0, Nat.succ_pos _⟩
  rw [he] at h1 h2
  calc (∫⁻ κ : Mt k (1 + r'), ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ)) ^ 2 ∂μK)
      = ∫⁻ _y : Mt k r', (∫⁻ κ : Mt k (1 + r'), ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ)) ^ 2 ∂μK) ∂μ₁ := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ y : Mt k r', ∫⁻ κ : Mt k (1 + r'),
          ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ * ιLev k 1 r' (Matrix.of y))) ^ 2 ∂μK ∂μ₁ := by
        refine lintegral_congr_ae (hae₁.mono fun y hy => ?_)
        have hrm : Measurable (rmulF (ιLev k 1 r' (Matrix.of y)) : Mt k (1 + r') → Mt k (1 + r')) :=
          Continuous.measurable (by unfold Formalism.FourierDecayAlt.B.rmulF; exact continuous_id.matrix_mul continuous_const)
        dsimp only
        conv_lhs => rw [← hμ.1.right _ (GlobalTheory.HCXi.blockEmb_mem_Kset k r' _ hy)]
        rw [lintegral_map hm hrm]
        simp only [Matrix.mul_assoc]
        rfl
    _ = ∫⁻ κ : Mt k (1 + r'), ∫⁻ y : Mt k r',
          ENNReal.ofReal (vHalf k (1 + r') (g * Matrix.of κ * ιLev k 1 r' (Matrix.of y))) ^ 2 ∂μ₁ ∂μK := hsw
    _ = ∫⁻ κ : Mt k (1 + r'), ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ e0 k r') ^
          (-((2 * (1 + r') + k : ℕ) : ℝ))) ∂μK := by
        refine lintegral_congr_ae (hae.mono fun κ hκ => ?_)
        obtain ⟨g₁, hg₁, hv⟩ := GlobalTheory.T.half_volume_levi_recursion k r' hk _ (gv_mul hg hκ.1)
        have hm3 : Measurable fun y : Mt k r' => ENNReal.ofReal (vHalf k r' (g₁ * Matrix.of y)) ^ 2 :=
          meas_v hk (continuous_const.matrix_mul cont_of)
        dsimp only
        rw [← sq_rpow (sqLen_nonneg _), ← mul_one (ENNReal.ofReal _ ^ 2), ← ih μ₁ hμ₁ g₁ hg₁,
          ← lintegral_const_mul _ hm3]
        refine lintegral_congr_ae (hae₁.mono fun y hy => ?_)
        dsimp only
        rw [hv _ hy.1, ENNReal.ofReal_mul (Real.rpow_nonneg (sqLen_nonneg _) _), mul_pow]
    _ = 1 := GlobalTheory.HCXi.Poisson.poisson_integral k (1 + r') μK (e0 k r') hk hμ h1 h2 g hg
end GlobalTheory.HCXi.LeOne
