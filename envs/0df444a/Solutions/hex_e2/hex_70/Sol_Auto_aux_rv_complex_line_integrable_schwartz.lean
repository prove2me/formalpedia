-- Prove2me | solution 1 for Auto.aux_rv_complex_line_integrable_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:21:12.186827+00:00
-- url     : https://prove2.me/submissions/86908591-d8f4-42b2-9a65-68119b363de2

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_15.hex_d7.Thm_Auto_aux_rv_scaleKernel_integrable
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (ε : Fin n → Fin 2) (f : Fin n → SchwartzMap (rteRealVector n) ℂ)
    (x : rteRealVector n) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ ↦
      (scaleKernel t unitIntervalKernel s : ℂ) * ∏ i,
        (complexComponent ε (fun i x ↦ f i x) i (x + s • coordinateAxis i) : ℂ)) := by
  let h : ℝ → ℂ := fun s ↦ ∏ i,
    (complexComponent ε (fun i x ↦ f i x) i (x + s • coordinateAxis i) : ℂ)
  have hh_meas : AEStronglyMeasurable h volume := by
    apply Continuous.aestronglyMeasurable
    dsimp [h]
    apply continuous_finsetProd
    intro i _
    unfold complexComponent
    split_ifs <;> fun_prop
  let C : ℝ := ∏ i, SchwartzMap.seminorm ℂ 0 0 (f i)
  have hh_bound : ∀ s : ℝ, ‖h s‖ ≤ C := by
    intro s
    dsimp [h, C]
    rw [norm_prod]
    refine Finset.prod_le_prod (fun i _ ↦ norm_nonneg _) ?_
    intro i _
    calc
      ‖(complexComponent ε (fun i x ↦ f i x) i
          (x + s • coordinateAxis i) : ℂ)‖ =
          |complexComponent ε (fun i x ↦ f i x) i
            (x + s • coordinateAxis i)| := Complex.norm_real _
      _ ≤ ‖f i (x + s • coordinateAxis i)‖ := by
        unfold complexComponent
        split_ifs <;> simp [Complex.abs_re_le_norm, Complex.abs_im_le_norm]
      _ ≤ SchwartzMap.seminorm ℂ 0 0 (f i) :=
        SchwartzMap.norm_le_seminorm ℂ (f i) _
  have hkernel : Integrable (fun s : ℝ ↦ (scaleKernel t unitIntervalKernel s : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (aux_rv_scaleKernel_integrable ht)
  have hmul := hkernel.smul_bdd C hh_meas (ae_of_all _ hh_bound)
  change Integrable ((fun s : ℝ ↦ (scaleKernel t unitIntervalKernel s : ℂ)) * h) volume
  exact hmul
end Auto
