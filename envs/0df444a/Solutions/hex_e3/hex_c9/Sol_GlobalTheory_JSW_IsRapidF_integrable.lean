-- Prove2me | solution 1 for GlobalTheory.JSW.IsRapidF.integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:04.869486+00:00
-- url     : https://prove2.me/submissions/883da1fe-ff19-41f2-8ba4-98d9478ebfe4

import Mathlib
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Theorems.hex_15.hex_7a.Thm_GlobalTheory_JSW_htGL_pos
import Theorems.hex_78.hex_fa.Thm_GlobalTheory_JSW_htGL_mul_le
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_JSW_measurable_comp_GL
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_JSW_IsTestInf_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}
namespace GlobalTheory.JSW
namespace IsRapidF
theorem _root_.solution {X Z : Type} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ν : Measure X}
    {k : X → ℂ} {γ : X → GL (Fin n) ℂ} {η : X → Z →L[ℝ] ℝ} (h : IsRapidF ν k γ η) {W : GL (Fin n) ℂ → ℂ}
    (hW : IsModGrowth W) (z : Z) (g : GL (Fin n) ℂ) :
    Integrable (fun x => k x * (𝐞 (η x z) : ℂ) * W (g * γ x)) ν := by
  obtain ⟨hc, C, N, hC⟩ := hW
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 1)
    exact nonneg_of_mul_nonneg_left this (pow_pos (htGL_pos _) _)
  refine ((h.2.2.2 N).const_mul (C * htGL g ^ N)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable ((h.1.mul ?_).mul ?_)
    · exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp (h.2.2.1 z)
    · exact measurable_comp_GL (F := fun q => W (g * q)) (by fun_prop) h.2.1
  · rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
    have h1 : htGL (g * γ x) ≤ htGL g * (htGL (γ x) * (1 + ‖η x‖)) :=
      (htGL_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (htGL_pos _).le (by linarith [norm_nonneg (η x)])) (htGL_pos _).le)
    have h2 := pow_le_pow_left₀ (htGL_pos _).le h1 N
    rw [mul_pow] at h2
    calc ‖k x‖ * ‖W (g * γ x)‖ ≤ ‖k x‖ * (C * (htGL g ^ N * (htGL (γ x) * (1 + ‖η x‖)) ^ N)) :=
          mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left h2 hC0)) (norm_nonneg _)
      _ = _ := by ring
end IsRapidF
end GlobalTheory.JSW
