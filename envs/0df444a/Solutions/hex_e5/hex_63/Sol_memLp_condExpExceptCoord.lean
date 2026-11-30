-- Prove2me | solution 1 for memLp_condExpExceptCoord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:49.460177+00:00
-- url     : https://prove2.me/submissions/2c022993-682b-470f-8bf9-be55ddf716cd

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_eb.hex_e0.Thm_condExpExceptCoord_stronglyMeasurable
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ) :
    MemLp (condExpExceptCoord (μs := μs) i f) 2 μˢ := by
  have hf_int := hf.integrable one_le_two
  have hf2 : Integrable (f^2) μˢ := hf.integrable_sq
  -- Get strong measurability - use AEStronglyMeasurable directly
  have hcond_asm : AEStronglyMeasurable (condExpExceptCoord (μs := μs) i f) μˢ := by
    -- Need StronglyMeasurable f, but we only have AEStronglyMeasurable
    -- The condExpExceptCoord of the mk equals condExpExceptCoord of f ae
    have hf_sm := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hae := hf.aestronglyMeasurable.ae_eq_mk
    have hsm := condExpExceptCoord_stronglyMeasurable (μs := μs) i
      (hf.aestronglyMeasurable.mk f) hf_sm
    -- Show condExpExceptCoord i f = condExpExceptCoord i (mk f) a.e.
    -- This follows from: f = mk f μˢ-a.e. implies the slice integrals are equal a.e.
    have hae_cond : condExpExceptCoord (μs := μs) i f =ᶠ[ae μˢ]
                    condExpExceptCoord (μs := μs) i (hf.aestronglyMeasurable.mk f) := by
      -- The update map preserves measure from μˢ × μ to μˢ
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                 (μˢ.prod (μs i)) μˢ := by
        constructor
        · exact measurable_update' (a := i)
        · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
            (measurable_update' (a := i)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hh measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi i
      -- f = mk f on μˢ-a.e., so f ∘ update = (mk f) ∘ update on (μˢ × μ)-a.e.
      have hae_prod : (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) =ᶠ[ae (μˢ.prod (μs i))]
                      (fun p => hf.aestronglyMeasurable.mk f (Function.update p.1 i p.2)) := by
        have := hmp.quasiMeasurePreserving.ae_eq hae
        filter_upwards [this] with p hp
        exact hp
      -- By Fubini: for μˢ-a.e. x, the slice functions are μ-a.e. equal
      have hslice_ae : ∀ᵐ x ∂μˢ, (fun y => f (Function.update x i y)) =ᶠ[ae (μs i)]
                       (fun y => hf.aestronglyMeasurable.mk f (Function.update x i y)) := by
        exact Measure.ae_ae_eq_curry_of_prod hae_prod
      -- Therefore the integrals are a.e. equal
      filter_upwards [hslice_ae] with x hx
      simp only [condExpExceptCoord]
      exact integral_congr_ae hx
    -- Apply AEStronglyMeasurable.congr
    exact hsm.aestronglyMeasurable.congr hae_cond.symm
  -- Use memLp_two_iff_integrable_sq
  rw [memLp_two_iff_integrable_sq hcond_asm]
  -- Need: ∫ (condExp f)² is finite
  -- We have hbound: ∫ (condExp f)² ≤ ∫ f², and ∫ f² is finite (from hf2)
  -- So ∫ (condExp f)² is finite, hence integrable
  have hcond_sq_int : Integrable (fun x => (condExpExceptCoord (μs := μs) i f x)^2) μˢ := by
    -- The conditional expectation of f² is integrable
    have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
               (μˢ.prod (μs i)) μˢ := by
      constructor
      · exact measurable_update' (a := i)
      · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
          (measurable_update' (a := i)).comp measurable_swap
        calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
              (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hh measurable_swap).symm
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
              rw [Measure.prod_swap]
          _ = μˢ := map_update_prod_pi i
    have hf2_prod : Integrable (fun p : (Fin n → Ω) × Ω => (f^2) (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
      hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
    have hcondE_sq_int : Integrable (condExpExceptCoord (μs := μs) i (f^2)) μˢ := by
      unfold condExpExceptCoord
      simpa [Pi.pow_apply] using hf2_prod.integral_prod_left
    -- Now use that (condExp f)² ≤ condExp(f²) ae (Jensen pointwise)
    -- First get slice integrability
    have hf_prod : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
      hmp.integrable_comp hf_int.aestronglyMeasurable |>.mpr hf_int
    have hf_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) :=
      hf_prod.prod_right_ae
    have hf2_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => (f^2) (Function.update x i y)) (μs i) :=
      hf2_prod.prod_right_ae
    -- Jensen pointwise
    have hjensen_ae : ∀ᵐ x ∂μˢ, (condExpExceptCoord (μs := μs) i f x)^2 ≤
        condExpExceptCoord (μs := μs) i (f^2) x := by
      filter_upwards [hf_slice_ae, hf2_slice_ae] with x hslice_int hslice_sq_int
      simp only [condExpExceptCoord, Pi.pow_apply]
      have hslice_sq_int' : Integrable (fun y => (f (Function.update x i y))^2) (μs i) := by
        have := hslice_sq_int
        simp only [Pi.pow_apply] at this
        exact this
      have hslice_memLp : MemLp (fun y => f (Function.update x i y)) 2 (μs i) := by
        rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
        exact hslice_sq_int'
      have hvar := variance_nonneg (fun y => f (Function.update x i y)) (μs i)
      rw [variance_eq_sub hslice_memLp] at hvar
      simp only [Pi.pow_apply] at hvar
      linarith
    -- Bound by integrable function
    apply Integrable.mono' hcondE_sq_int
    · exact hcond_asm.pow 2
    · filter_upwards [hjensen_ae] with x hx
      -- Goal: ‖(condExpExceptCoord i f x)^2‖ ≤ condExpExceptCoord i (f^2) x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hx
  exact hcond_sq_int
