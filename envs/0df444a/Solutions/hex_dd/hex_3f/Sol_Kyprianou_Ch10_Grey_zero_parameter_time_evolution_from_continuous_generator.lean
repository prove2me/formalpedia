-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.zero_parameter_time_evolution_from_continuous_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:51:34.263642+00:00
-- url     : https://prove2.me/submissions/bedb0b82-beed-45e3-b857-8e9dfea826d3

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (U : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (hG : Continuous G)
    (hSpace : ∀ t, ContinuousWithinAt (U t) (Ici 0) 0)
    (hMono : ∀ t ≥ 0, MonotoneOn (U t) (Ici 0))
    (hNon : ∀ t ≥ 0, ∀ q ≥ 0, 0 ≤ U t q)
    (hTime : ∀ q > 0, Continuous (fun t => U t q))
    (hInit : HasDerivWithinAt (fun t => U t 0) (G (U 0 0)) (Ici 0) 0)
    (hPos : ∀ q > 0, ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (G (U t q)) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => U s 0) (G (U t 0)) (Ici 0) t := by
  let V := fun s => G (U s 0)
  let a (n : ℕ) : ℝ := 1/(n+1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha1 (n : ℕ) : a n ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA : Tendsto a atTop (𝓝[Ici (0:ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (ha n).le⟩
  have hVa (s : ℝ) :
      Tendsto (fun n => G (U s (a n))) atTop (𝓝 (V s)) :=
    hG.continuousAt.tendsto.comp ((hSpace s).tendsto.comp hA)
  have hVm : Measurable V := measurable_of_tendsto_metrizable
    (f := fun n s => G (U s (a n))) (fun n => (hG.comp (hTime _ (ha n))).measurable)
    (tendsto_pi_nhds.2 hVa)
  have H (T : ℝ) (hT : 0 ≤ T) :
      IntegrableOn V (Icc 0 T) ∧ (∫ s in (0:ℝ)..T, V s) = U T 0 - U 0 0 := by
    obtain ⟨p,hp,hP⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩)
      (hTime 1 zero_lt_one).continuousOn
    let B := U p 1
    have hR : ∀ s ∈ Icc (0:ℝ) T, ∀ q ∈ Icc (0:ℝ) 1, U s q ∈ Icc 0 B := by
      intro s hs q hq
      exact ⟨hNon s hs.1 q hq.1, (hMono s hs.1 hq.1 (show (1:ℝ) ∈ Ici 0 by simp) hq.2).trans (hP hs)⟩
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := G) (s := Icc 0 B) hG.continuousOn
    have hVc : IntegrableOn V (Icc 0 T) := by
      apply (integrable_const C : Integrable (fun _ : ℝ => C) (volume.restrict (Icc 0 T))).mono'
        hVm.aestronglyMeasurable
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => hC _ (hR s hs 0 ⟨le_rfl,zero_le_one⟩)
    have hDCT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n s => G (U s (a n))) (f := V) (a := (0:ℝ)) (b := T) (μ := volume)
      (fun _ => C) (Eventually.of_forall fun n => (hG.comp (hTime _ (ha n))).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun s hs => hC _
        (hR s (by rw [uIoc_of_le hT] at hs; exact ⟨hs.1.le,hs.2⟩) (a n) ⟨(ha n).le,ha1 n⟩))
      intervalIntegrable_const (Eventually.of_forall fun s _ => hVa s)
    have hFTC (n : ℕ) : (∫ s in (0:ℝ)..T, G (U s (a n))) = U T (a n) - U 0 (a n) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT (hTime _ (ha n)).continuousOn
        (fun s hs => (hPos _ (ha n) s hs.1.le).mono ((fun _ hx => hs.1.le.trans (le_of_lt hx)))) ?_
      exact (hG.comp (hTime _ (ha n))).intervalIntegrable 0 T
    have hlim := (((hSpace T).tendsto.comp hA).sub ((hSpace 0).tendsto.comp hA)).congr (fun n => (hFTC n).symm)
    exact ⟨hVc,tendsto_nhds_unique hDCT hlim⟩
  by_cases ht0 : t = 0
  · subst t
    exact hInit
  have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hEq : (fun s => U s 0) =ᶠ[𝓝 t] (fun s => (∫ r in (0:ℝ)..s, V r) + U 0 0) := by
    filter_upwards [Ioi_mem_nhds hp] with s hs
    rw [(H s (le_of_lt hs)).2]
    ring
  have hC : ContinuousAt (fun s => U s 0) t := by
    let s := Icc (0:ℝ) (t+1)
    have hs : s ∈ 𝓝 t := Icc_mem_nhds hp (by linarith)
    have hV0 : ContinuousOn (fun s => ∫ r in (0:ℝ)..s, V r) s := by
      rw [show s = uIcc (0:ℝ) (t+1) by exact (uIcc_of_le (by linarith)).symm]
      exact intervalIntegral.continuousOn_primitive_interval (by
        rw [uIcc_of_le (by linarith : 0 ≤ t+1)]
        exact (H (t+1) (by linarith)).1)
    exact (((hV0.continuousAt hs).add continuousAt_const).congr hEq.symm)
  have hder := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
    (f := V) ((intervalIntegrable_iff_integrableOn_Icc_of_le ht enorm_ne_top).mpr (H t ht).1)
    hVm.stronglyMeasurable.stronglyMeasurableAtFilter (hG.continuousAt.comp hC)
  exact ((hder.add_const (U 0 0)).congr_of_eventuallyEq hEq).hasDerivWithinAt
