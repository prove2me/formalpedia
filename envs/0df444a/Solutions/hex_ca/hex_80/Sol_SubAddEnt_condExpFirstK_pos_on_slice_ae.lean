-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_pos_on_slice_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:55.102556+00:00
-- url     : https://prove2.me/submissions/68cd80ac-1e64-4b03-ac8d-74154e0d1b84

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_31.hex_4f.Thm_SubAddEnt_map_select_coords_prod_pi
import Theorems.hex_15.hex_c6.Thm_SubAddEnt_condExpFirstK_nonneg_ae
import Theorems.hex_15.hex_d1.Thm_SubAddEnt_condExpFirstK_measurable
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ) :
    ∀ᵐ x ∂μˢ, ∀ᵐ y ∂(μs i), 0 < f (Function.update x i y) →
      0 < condExpFirstK (μs := μs) i.succ f (Function.update x i y) := by
  -- The integrand g(w, z) = f(if j < i+1 then w_j else z_j)
  let g : (Fin n → Ω) → (Fin n → Ω) → ℝ := fun w z =>
    f (fun j => if j.val < (i.succ : Fin (n+1)).val then w j else z j)

  -- Key: The map (x, y) ↦ update x i y is measure-preserving from μˢ.prod (μs i) to μˢ.
  -- This allows us to transfer a.e. properties from μˢ to the product measure.
  have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
               (μˢ.prod (μs i)) μˢ := by
    constructor
    · exact measurable_update' (a := i)
    · -- map (x, y) ↦ update x i y pushes forward μˢ × (μs i) to μˢ
      have hg' : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
        (measurable_update' (a := i)).comp measurable_swap
      calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
            (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg' measurable_swap).symm
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
            rw [Measure.prod_swap]
        _ = μˢ := map_update_prod_pi i

  let bad : (Fin n → Ω) × Ω → Prop := fun p =>
    condExpFirstK (μs := μs) i.succ f (Function.update p.1 i p.2) = 0 ∧
    f (Function.update p.1 i p.2) > 0

  let S : Set (Fin n → Ω) := {z | condExpFirstK (μs := μs) i.succ f z = 0 ∧ f z > 0}

  have hS_meas : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact (condExpFirstK_measurable i.succ f hf_meas) (measurableSet_singleton 0)
    · exact measurableSet_preimage hf_meas measurableSet_Ioi

  have h_bad_eq_preimage : {p : (Fin n → Ω) × Ω | bad p} =
      (fun p => Function.update p.1 i p.2) ⁻¹' S := by
    ext p
    simp only [S, bad, Set.mem_setOf_eq, Set.mem_preimage]

  have hS_null : μˢ S = 0 := by
    set φ := fun p : (Fin n → Ω) × (Fin n → Ω) =>
      (fun j : Fin n => if j.val < i.succ.val then p.1 j else p.2 j) with hφ_def

    have hφ_meas : Measurable φ := by
      apply measurable_pi_lambda
      intro j
      by_cases h : j.val < i.succ.val
      · simp only [hφ_def, if_pos h]; exact measurable_fst.eval
      · simp only [hφ_def, if_neg h]; exact measurable_snd.eval

    have hφ_mp : MeasurePreserving φ (μˢ.prod μˢ) μˢ :=
      ⟨hφ_meas, map_select_coords_prod_pi i.succ⟩

    have hT_φ : ∀ x y, condExpFirstK (μs := μs) i.succ f (φ (x, y)) =
        condExpFirstK (μs := μs) i.succ f x := by
      intro x y
      unfold condExpFirstK
      congr 1 with w
      simp only [hφ_def]
      congr 1 with j
      by_cases hj : j.val < i.succ.val
      · rw [if_pos hj, if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj]

    have hφ_preimage : φ ⁻¹' S = {p : (Fin n → Ω) × (Fin n → Ω) |
        condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0} := by
      ext ⟨x, y⟩
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, hT_φ x y]

    have h_meas_eq : μˢ S = (μˢ.prod μˢ) (φ ⁻¹' S) := by
      rw [← Measure.map_apply hφ_meas hS_meas]
      rw [hφ_mp.map_eq]

    rw [h_meas_eq]

    have hfφ_nn : 0 ≤ᵐ[μˢ.prod μˢ] (f ∘ φ) := hφ_mp.quasiMeasurePreserving.ae hf_nn

    have hfφ_ae_ae : ∀ᵐ x ∂μˢ, ∀ᵐ y ∂μˢ, 0 ≤ f (φ (x, y)) := by
      exact Measure.ae_ae_of_ae_prod hfφ_nn

    have hfφ_int : Integrable (f ∘ φ) (μˢ.prod μˢ) :=
      hφ_mp.integrable_comp_of_integrable hf_int

    have hint_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (φ (x, y))) μˢ := by
      have := Integrable.prod_right_ae hfφ_int
      filter_upwards [this] with x hx
      exact hx

    have hT_eq_int : ∀ x, condExpFirstK (μs := μs) i.succ f x = ∫ y, f (φ (x, y)) ∂μˢ := by
      intro x
      unfold condExpFirstK
      simp only [hφ_def]

    have h_fiber_null : ∀ᵐ x ∂μˢ, condExpFirstK (μs := μs) i.succ f x = 0 →
        ∀ᵐ y ∂μˢ, f (φ (x, y)) ≤ 0 := by
      filter_upwards [hfφ_ae_ae, hint_ae] with x hnn hint hT_zero
      have h_int_zero : ∫ y, f (φ (x, y)) ∂μˢ = 0 := by
        rw [← hT_eq_int x, hT_zero]
      have h_eq_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h_int_zero
      filter_upwards [h_eq_zero] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy]

    rw [hφ_preimage]

    have hset_meas : MeasurableSet {p : (Fin n → Ω) × (Fin n → Ω) |
        condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0} := by
      apply MeasurableSet.inter
      · exact (condExpFirstK_measurable i.succ f hf_meas).comp measurable_fst
              (measurableSet_singleton 0)
      · exact (hf_meas.comp hφ_meas) measurableSet_Ioi

    apply Measure.measure_prod_null_of_ae_null hset_meas
    filter_upwards [h_fiber_null, hfφ_ae_ae] with x hfiber hnn
    show μˢ (Prod.mk x ⁻¹' {p | condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0}) = 0

    have h_fiber_eq : Prod.mk x ⁻¹' {p | condExpFirstK (μs := μs) i.succ f p.1 = 0 ∧ f (φ p) > 0} =
        {y | condExpFirstK (μs := μs) i.succ f x = 0 ∧ f (φ (x, y)) > 0} := rfl
    rw [h_fiber_eq]

    by_cases hT : condExpFirstK (μs := μs) i.succ f x = 0
    · have hfφ_le : ∀ᵐ y ∂μˢ, f (φ (x, y)) ≤ 0 := hfiber hT
      have h_zero_ae : ∀ᵐ y ∂μˢ, f (φ (x, y)) = 0 := by
        filter_upwards [hnn, hfφ_le] with y hge hle
        linarith
      rw [ae_iff] at h_zero_ae
      apply measure_mono_null _ h_zero_ae
      intro y ⟨_, hpos⟩
      exact ne_of_gt hpos
    · have h_empty : {y | condExpFirstK (μs := μs) i.succ f x = 0 ∧ f (φ (x, y)) > 0} = ∅ := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨hTeq, _⟩
        exact hT hTeq
      rw [h_empty, measure_empty]

  have h_bad_null : (μˢ.prod (μs i)) {p | bad p} = 0 := by
    rw [h_bad_eq_preimage]
    rw [← Measure.map_apply measurable_update' hS_meas, hmp.map_eq]
    exact hS_null

  have hT_nonneg_ae_prod : ∀ᵐ p ∂(μˢ.prod (μs i)),
      0 ≤ condExpFirstK (μs := μs) i.succ f (Function.update p.1 i p.2) := by
    have hT_nonneg := condExpFirstK_nonneg_ae (μs := μs) i.succ f hf_nn
    have h_bad_null : μˢ {x | ¬(0 ≤ condExpFirstK (μs := μs) i.succ f x)} = 0 := by
      rw [← ae_iff]
      exact hT_nonneg
    rw [ae_iff]
    have h_eq : {p : (Fin n → Ω) × Ω | ¬0 ≤ condExpFirstK (μs := μs) i.succ f (Function.update p.1 i p.2)} =
        (fun p => Function.update p.1 i p.2) ⁻¹' {x | ¬0 ≤ condExpFirstK (μs := μs) i.succ f x} := rfl
    rw [h_eq]
    have hbad_meas : MeasurableSet {x | ¬0 ≤ condExpFirstK (μs := μs) i.succ f x} :=
      (condExpFirstK_measurable i.succ f hf_meas) measurableSet_Ici.compl
    rw [← Measure.map_apply (measurable_update' (a := i)) hbad_meas, hmp.map_eq]
    exact h_bad_null

  have h_T_nonneg_ae_ae := Measure.ae_ae_of_ae_prod hT_nonneg_ae_prod

  have h_ae_ae := @Measure.ae_ae_of_ae_prod _ _ _ _ μˢ (μs i) _ (fun p => ¬bad p) ?_
  · filter_upwards [h_ae_ae, h_T_nonneg_ae_ae] with x hx hTx
    filter_upwards [hx, hTx] with y hy hT_nonneg
    intro hf_pos
    simp only [bad, not_and, not_lt] at hy
    by_contra hT_le
    push Not at hT_le
    have hT_eq_zero : condExpFirstK (μs := μs) i.succ f (Function.update x i y) = 0 :=
      le_antisymm hT_le hT_nonneg
    have hf_le := hy hT_eq_zero
    linarith
  · rw [ae_iff]
    have h_eq : {a : (Fin n → Ω) × Ω | ¬¬bad a} = {a | bad a} := by
      ext a; simp only [Set.mem_setOf_eq, not_not]
    rw [h_eq]
    exact h_bad_null
end SubAddEnt
