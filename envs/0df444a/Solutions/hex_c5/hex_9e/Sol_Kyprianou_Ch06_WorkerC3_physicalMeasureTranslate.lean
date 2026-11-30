-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.physicalMeasureTranslate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:34:22.211943+00:00
-- url     : https://prove2.me/submissions/3bfb50e5-5c6f-484d-942b-e31a77670512

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Nonnegative physical-time measure is invariant under translation
of a subset of the half-line by a nonnegative time. -/
theorem solution (a : NNReal) (A : Set NNReal) :
    let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    μ ((fun t : NNReal => a+t) '' A) = μ A := by
  classical
  let m : Measure ℝ := volume.restrict (Ici 0)
  let μ := Measure.map Real.toNNReal m
  let f : NNReal → ℝ := fun t => t
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hmap : μ.map f = m := by
    rw [Measure.map_map hf.measurable measurable_real_toNNReal]
    calc
      _ = Measure.map id m := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:ℝ)))] with x hx
        exact Real.coe_toNNReal x hx
      _ = m := Measure.map_id
  have hμ (B : Set NNReal) : μ B = volume (f '' B) := by
    have h := hf.map_apply μ (f '' B)
    rw [hmap, Set.preimage_image_eq _ hf.injective] at h
    have hsub : f '' B ⊆ Ici 0 := by
      rintro _ ⟨t,ht,rfl⟩
      exact t.property
    rw [show m (f '' B) = volume (f '' B) by
      rw [Measure.restrict_apply' measurableSet_Ici,inter_eq_left.mpr hsub]] at h
    exact h.symm
  change μ ((fun t : NNReal => a+t) '' A) = μ A
  rw [hμ,hμ]
  have heq : f '' ((fun t : NNReal => a+t) '' A) = (fun x : ℝ => x+(a:ℝ)) '' (f '' A) := by
    ext x
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨f t,⟨t,ht,rfl⟩,by simp [f,add_comm]⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨a+t,⟨t,ht,rfl⟩,by simp [f,add_comm]⟩
  rw [heq]
  let g : ℝ → ℝ := fun x => x+(a:ℝ)
  have hg : MeasurableEmbedding g :=
    (Homeomorph.addRight (a:ℝ)).measurableEmbedding
  have h := hg.map_apply volume (g '' (f '' A))
  rw [(measurePreserving_add_right volume (a:ℝ)).map_eq,
    Set.preimage_image_eq _ hg.injective] at h
  exact h
