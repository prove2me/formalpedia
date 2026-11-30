-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.sphereVolume_coordinateStrip_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:29:11.816455+00:00
-- url     : https://prove2.me/submissions/7485b352-555b-4dea-8b1e-8a7232db0fb8

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Mathlib.Tactic

section
open MeasureTheory Set SoberonConvexBody SoberonConvexBody.SphereGeometry
open scoped Pointwise

theorem aux_mp (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (sphereMap e) sphereVolume sphereVolume := by
  have hm : Measurable (sphereMap e) := (sphereMap e).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have key : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' s)) = e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨sphereMap e u, hu, rfl⟩, ?_⟩
      simp
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨(sphereMap e).symm u, by simpa using hu, rfl⟩, ?_⟩
      apply e.injective
      simpa using h
  rw [key]
  refine (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb ?_ _
  exact e.toHomeomorph.measurableEmbedding

theorem aux_odd (e : V ≃ₗᵢ[ℝ] V) (f : UnitSphere → ℝ) (h : ∀ᵐ u ∂ sphereVolume, f (sphereMap e u) = -f u) :
    (∫ u, f u ∂ sphereVolume) = 0 := by
  have h1 := (aux_mp e).integral_comp (sphereMap e).measurableEmbedding f
  rw [integral_congr_ae h, integral_neg] at h1
  linarith

theorem aux_null (i : Fin 4) : ∀ᵐ u : UnitSphere ∂ sphereVolume, (u : V) i ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hs : MeasurableSet {u : UnitSphere | (u : V) i = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ hs]
  have : volume (Ioo (0:ℝ) 1 • (Subtype.val '' {u : UnitSphere | (u : V) i = 0})) = 0 := by
    refine measure_mono_null (t := (coordinateKernel i : Set V)) ?_ ?_
    · rintro x ⟨r, _, y, ⟨u, hu, rfl⟩, rfl⟩
      show (r • (u : V)) i = 0
      have hu' : (u : V) i = 0 := hu
      simp [hu']
    · refine Measure.addHaar_submodule volume _ ?_
      intro h
      have : (EuclideanSpace.single i (1:ℝ) : V) ∈ coordinateKernel i := by rw [h]; trivial
      have : (EuclideanSpace.single i (1:ℝ) : V) i = 0 := this
      simp at this
  rw [this, mul_zero]
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem _root_.solution (i : Fin 4) (h : Real) (hh : 0 ≤ h) :
    sphereVolume (coordinateStrip i h) ≤ ENNReal.ofReal (64 * h)  := by
  have hs : MeasurableSet (coordinateStrip i h) := (isClosed_le (by fun_prop) continuous_const).measurableSet
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ hs]
  have hsub : Ioo (0:ℝ) 1 • (Subtype.val '' (coordinateStrip i h)) ⊆ coordinateBox i h := by
    rintro x ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩ j
    have hu' : |(u : V) i| ≤ h := hu
    show |(r • (u:V)) j| ≤ _
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr.1]
    split_ifs with hj
    · subst hj
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hu'
    · refine (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans ?_
      have := PiLp.norm_apply_le (u:V) j
      rwa [norm_coe, Real.norm_eq_abs] at this
  have hbox : volume (coordinateBox i h) = ENNReal.ofReal (16 * h) := by
    have e : coordinateBox i h = (WithLp.ofLp) ⁻¹' (Set.univ.pi (fun j : Fin 4 => Set.Icc (-(if j = i then h else 1)) (if j = i then h else 1))) := by
      ext x
      simp only [coordinateBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [e, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet, volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add]
    have : ∀ j : Fin 4, ENNReal.ofReal ((if j = i then h else 1) + (if j = i then h else 1))
        = ENNReal.ofReal (if j = i then 2*h else 2) := by
      intro j; congr 1; split_ifs <;> ring
    simp only [this]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by split_ifs <;> linarith)]
    congr 1
    rw [Fin.prod_univ_four]
    fin_cases i <;> simp <;> ring
  have hd : Module.finrank ℝ V = 4 := by simp
  rw [hd]
  calc ((4:ℕ):ENNReal) * volume (Ioo (0:ℝ) 1 • (Subtype.val '' (coordinateStrip i h)))
      ≤ ((4:ℕ):ENNReal) * ENNReal.ofReal (16 * h) := by
        gcongr
        exact (measure_mono hsub).trans hbox.le
    _ = ENNReal.ofReal (64 * h) := by
        rw [show (64:ℝ) * h = 4 * (16 * h) by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num

