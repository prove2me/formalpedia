-- Prove2me | solution 1 for Kyprianou.Ch05.creepingDensityFromMeasureIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:12.779062+00:00
-- url     : https://prove2.me/submissions/4d8c605f-b2ea-4a10-901d-546c56a5e0a8

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Given the measure identity and the conditional positivity-continuity theorem, zero drift forces zero creeping, while positive drift gives a nonzero density and hence conditional propagation. Rescale the density by the inverse drift. -/
theorem solution
    (p : ℝ → ℝ) (V : Measure ℝ) (d : ℝ)
    (hV : V ≠ 0)
    (hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ p x)
    (hMeas : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hProp : (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      ContinuousOn p (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 < p x)
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V) :
    (d = 0 → ∀ x : ℝ, 0 < x → p x = 0) ∧
    (0 < d → ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < u x) ∧
      V = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (u x)) ∧
      (∀ x : ℝ, 0 < x → p x = d*u x)) := by
  classical
  let M := (volume : Measure ℝ).restrict (Ioi 0)
  let g := fun x : ℝ => ENNReal.ofReal (if 0 < x then p x else 0)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hMeas
  have he : M.withDensity g = ENNReal.ofReal d • V := by
    rw [← hId]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [g,show 0 < x from hx]
  constructor
  · intro hd x hx
    by_contra hn
    have hp := lt_of_le_of_ne (hNonneg x hx) (Ne.symm hn)
    have hall := (hProp ⟨x,hx,hp⟩).2
    have hz : M.withDensity g = 0 := by simp [he,hd]
    have hae := (withDensity_eq_zero_iff hg.aemeasurable).mp hz
    have hf : ∀ᵐ z ∂M, False := by
      filter_upwards [hae,ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz hzp
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (hall z hzp)))
        (by simpa [g,show 0 < z from hzp] using hz)
    have hM : M univ = 0 := by simpa [ae_iff] using hf
    have hle : M (Icc (1 : ℝ) 2) ≤ M univ := measure_mono (subset_univ _)
    rw [Measure.restrict_apply measurableSet_Icc,
      show Icc (1 : ℝ) 2 ∩ Ioi 0 = Icc 1 2 from
        inter_eq_left.mpr (fun t ht => lt_of_lt_of_le (by norm_num) ht.1),
      Real.volume_Icc,hM] at hle
    norm_num at hle
  · intro hd
    have hc : ENNReal.ofReal d ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hd)
    have hi : (ENNReal.ofReal d)⁻¹ * ENNReal.ofReal d = 1 :=
      ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top
    have hsome : ∃ x : ℝ, 0 < x ∧ 0 < p x := by
      by_contra! hn
      have hz : M.withDensity g = 0 := by
        have hae : g =ᵐ[M] 0 := by
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
          simp [g,show 0 < x from hx, ENNReal.ofReal_eq_zero.mpr (hn x hx)]
        rw [withDensity_congr_ae hae,withDensity_zero]
      have hz' := congrArg (fun m : Measure ℝ => (ENNReal.ofReal d)⁻¹ • m) (he.symm.trans hz)
      rw [smul_smul,hi,one_smul,smul_zero] at hz'
      exact hV hz'
    obtain ⟨hcont,hpos⟩ := hProp hsome
    refine ⟨fun x => p x / d, hcont.div_const d, fun x hx => div_pos (hpos x hx) hd,?_,?_⟩
    · calc
        V = (ENNReal.ofReal d)⁻¹ • M.withDensity g := by rw [he,smul_smul,hi,one_smul]
        _ = M.withDensity ((ENNReal.ofReal d)⁻¹ • g) := (withDensity_smul _ hg).symm
        _ = _ := by
          apply withDensity_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
          change (ENNReal.ofReal d)⁻¹ * g x = ENNReal.ofReal (p x / d)
          rw [show g x = ENNReal.ofReal (p x) by simp [g,show 0 < x from hx],
            ENNReal.ofReal_div_of_pos hd,div_eq_mul_inv,mul_comm]
    · intro x hx
      field_simp

