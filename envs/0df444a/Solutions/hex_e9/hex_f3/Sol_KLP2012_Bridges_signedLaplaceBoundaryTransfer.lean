-- Prove2me | solution 1 for KLP2012.Bridges.signedLaplaceBoundaryTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:05:55.926997+00:00
-- url     : https://prove2.me/submissions/bb522328-0f4a-45ba-8b0f-0657ba3d4a29

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (g w : ℝ → ℝ) (b : ℝ)
    (hw : ∀ t ∈ Ioi (0:ℝ), 0 ≤ w t) (hg : AntitoneOn g (Ioi (0:ℝ)))
    (hi : ∀ x>b,IntegrableOn (fun t=>Real.exp (-x*t)*(w t*g t)) (Ioi (0:ℝ)) μ)
    (c : ℝ) (hc : 0≤c)
    (hlim : Tendsto (fun x => ∫ t in Ioi (0:ℝ), Real.exp (-x*t)*(w t*g t) ∂μ)
      (𝓝[>] b) (𝓝 c)) :
    ∀ x>b,0≤∫ t in Ioi (0:ℝ),Real.exp (-x*t)*(w t*g t) ∂μ := by
  classical
  by_cases hn : ∃ t ∈ Ioi (0:ℝ), g t < 0
  · obtain ⟨r,hr,hrg⟩ := hn
    let A := {t : ℝ | 0<t ∧ 0<g t}
    have hBound : BddAbove A := by
      refine ⟨r, ?_⟩
      intro t ht
      by_contra! hrt
      have h := hg hr ht.1 hrt.le
      linarith [ht.2]
    let a := if A.Nonempty then sSup A else 0
    have hpt (x y t : ℝ) (hyx : y≤x) (ht : t ∈ Ioi (0:ℝ)) :
        Real.exp (-(x-y)*a) * (Real.exp (-y*t)*(w t*g t)) ≤
          Real.exp (-x*t)*(w t*g t) := by
      have he : Real.exp (-(x-y)*t)*(Real.exp (-y*t)*(w t*g t)) =
          Real.exp (-x*t)*(w t*g t) := by
        rw [←mul_assoc,←Real.exp_add]
        congr 2
        ring
      rw [←he]
      rcases lt_trichotomy (g t) 0 with hn | hz | hp
      · have hat : a≤t := by
          by_cases HA : A.Nonempty
          · simp only [a,if_pos HA]
            apply csSup_le HA
            intro u hu
            by_contra! htu
            have hh := hg ht hu.1 htu.le
            linarith [hu.2]
          · simp only [a,if_neg HA]
            exact (mem_Ioi.mp ht).le
        have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hat (neg_nonpos.mpr (sub_nonneg.mpr hyx)))
        exact mul_le_mul_of_nonpos_right hex
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (mul_nonpos_of_nonneg_of_nonpos (hw t ht) hn.le))
      · simp [hz]
      · have hta : t≤a := by
          have hT : t∈A := ⟨ht,hp⟩
          simp only [a,if_pos (show A.Nonempty from ⟨t,hT⟩)]
          exact le_csSup hBound hT
        have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hta (neg_nonpos.mpr (sub_nonneg.mpr hyx)))
        exact mul_le_mul_of_nonneg_right hex
          (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hw t ht) hp.le))
    intro x hx
    haveI : NeBot (𝓝[>] b) := nhdsWithin_Ioi_neBot le_rfl
    have hcont : Continuous (fun y : ℝ => Real.exp (-(x-y)*a)) := by fun_prop
    have hT : Tendsto (fun y : ℝ => Real.exp (-(x-y)*a)) (𝓝[>] b) (𝓝 (Real.exp (-(x-b)*a))) :=
      hcont.continuousAt.continuousWithinAt
    have lim := hT.mul hlim
    apply (mul_nonneg (Real.exp_nonneg (-(x-b)*a)) hc).trans
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hyx
    have hcmp := integral_mono_ae ((hi y hy).const_mul (Real.exp (-(x-y)*a))) (hi x hx)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
        (fun t ht=>hpt x y t (mem_Iio.mp hyx).le ht)))
    simpa only [integral_const_mul] using hcmp
  · intro x hx
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=μ)] with t ht
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hw t ht) (le_of_not_gt (fun h=>hn ⟨t,ht,h⟩)))
