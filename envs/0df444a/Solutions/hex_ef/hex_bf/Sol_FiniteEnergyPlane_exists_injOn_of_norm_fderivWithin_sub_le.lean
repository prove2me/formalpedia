-- Prove2me | solution 1 for FiniteEnergyPlane.exists_injOn_of_norm_fderivWithin_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T20:53:58.11351+00:00
-- url     : https://prove2.me/submissions/ac7c3506-e7da-4339-accb-a7206ce40d4a

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact



namespace FiniteEnergyPlane

open Metric Set Topology

theorem exists_injOn_of_norm_fderivWithin_sub_le_aux {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set F) (hs : IsCompact s) (hsc : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (u₀ : F → E)
    (hu₀ : ContDiffOn ℝ 1 u₀ s) (hinj : InjOn u₀ s)
    (hd : ∀ z ∈ s, Function.Injective (fderivWithin ℝ u₀ s z)) :
    ∃ δ > 0, ∀ u : F → E, DifferentiableOn ℝ u s →
      (∀ z ∈ s, ‖u z - u₀ z‖ ≤ δ ∧ ‖fderivWithin ℝ u s z - fderivWithin ℝ u₀ s z‖ ≤ δ) →
      InjOn u s ∧ ∀ z ∈ s, Function.Injective (fderivWithin ℝ u s z) := by
  set D := fderivWithin ℝ u₀ s with hD
  have hDc : ContinuousOn D s := hu₀.continuousOn_fderivWithin hsu le_rfl
  have hu₀c : ContinuousOn u₀ s := hu₀.continuousOn
  -- uniform lower bound on the derivative
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ z ∈ s, ∀ v : F, m * ‖v‖ ≤ ‖D z v‖ := by
    have hT : IsCompact (s ×ˢ sphere (0 : F) 1) := hs.prod (isCompact_sphere 0 1)
    have hcont : ContinuousOn (fun p : F × F => ‖D p.1 p.2‖) (s ×ˢ sphere (0 : F) 1) := by
      refine ContinuousOn.norm ?_
      exact (hDc.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    have hpos : ∀ p ∈ s ×ˢ sphere (0 : F) 1, (0 : ℝ) < ‖D p.1 p.2‖ := by
      rintro ⟨z, v⟩ ⟨hz, hv⟩
      refine norm_pos_iff.2 fun h0 => ?_
      have : v = 0 := hd z hz (by rw [h0, map_zero])
      rw [mem_sphere_zero_iff_norm, this, norm_zero] at hv
      exact zero_ne_one hv
    obtain ⟨m, hm0, hm⟩ := hT.exists_forall_le' hcont hpos
    refine ⟨m, hm0, fun z hz v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h1 := hm (z, ‖v‖⁻¹ • v) ⟨hz, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']⟩
      simp only [map_smul, norm_smul, norm_inv, norm_norm] at h1
      have := mul_le_mul_of_nonneg_left h1 hvn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul, mul_comm] at this
  -- uniform continuity of the derivative
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuousOn_iff_le.1
    (hs.uniformContinuousOn_of_continuous hDc) (m / 4) (by positivity)
  -- separation of far-apart pairs
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ z ∈ s, ∀ w ∈ s, η ≤ dist z w → c ≤ ‖u₀ z - u₀ w‖ := by
    set P := (s ×ˢ s) ∩ {p : F × F | η ≤ dist p.1 p.2} with hP
    have hPc : IsCompact P :=
      (hs.prod hs).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    have hcont : ContinuousOn (fun p : F × F => ‖u₀ p.1 - u₀ p.2‖) P := by
      refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
      · exact hu₀c.comp continuousOn_fst fun p hp => hp.1.1
      · exact hu₀c.comp continuousOn_snd fun p hp => hp.1.2
    have hpos : ∀ p ∈ P, (0 : ℝ) < ‖u₀ p.1 - u₀ p.2‖ := by
      rintro ⟨z, w⟩ ⟨⟨hz, hw⟩, hzw⟩
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have hzweq : z = w := hinj hz hw h
      have hzw' : η ≤ dist z w := hzw
      have h0 : dist z w = 0 := by rw [hzweq]; exact dist_self w
      linarith
    obtain ⟨c, hc0, hc⟩ := hPc.exists_forall_le' hcont hpos
    exact ⟨c, hc0, fun z hz w hw h => hc (z, w) ⟨⟨hz, hw⟩, h⟩⟩
  refine ⟨min (m / 4) (c / 4), by positivity, fun u hu hclose => ?_⟩
  have hδm : min (m / 4) (c / 4) ≤ m / 4 := min_le_left _ _
  have hδc : min (m / 4) (c / 4) ≤ c / 4 := min_le_right _ _
  refine ⟨fun z hz w hw huzw => ?_, fun z hz => ?_⟩
  · by_contra hne
    rcases le_or_gt (dist z w) η with hzw | hzw
    · set s' := s ∩ closedBall w η
      have hs' : Convex ℝ s' := hsc.inter (convex_closedBall w η)
      have hderiv : ∀ x ∈ s', HasFDerivWithinAt (fun x => u x - D w x)
          (fderivWithin ℝ u s x - D w) s' x := fun x hx =>
        ((hu x hx.1).hasFDerivWithinAt.mono inter_subset_left).sub (D w).hasFDerivWithinAt
      have hbound : ∀ x ∈ s', ‖fderivWithin ℝ u s x - D w‖ ≤ m / 2 := by
        intro x hx
        have h1 := (hclose x hx.1).2
        have h2 : ‖D x - D w‖ ≤ m / 4 := by
          have := hη x hx.1 w hw (by simpa [dist_comm] using mem_closedBall.1 hx.2)
          rwa [dist_eq_norm] at this
        calc ‖fderivWithin ℝ u s x - D w‖
            = ‖(fderivWithin ℝ u s x - D x) + (D x - D w)‖ := by abel_nf
          _ ≤ ‖fderivWithin ℝ u s x - D x‖ + ‖D x - D w‖ := norm_add_le _ _
          _ ≤ m / 2 := by linarith
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hs'
        (⟨hw, mem_closedBall_self hη0.le⟩ : w ∈ s') (⟨hz, by simpa using hzw⟩ : z ∈ s')
      have heq : (u z - D w z) - (u w - D w w) = -(D w (z - w)) := by
        rw [huzw, map_sub]; abel
      rw [heq, norm_neg] at hmv
      have hlow := hm w hw (z - w)
      have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      nlinarith
    · have h1 := hc z hz w hw hzw.le
      have h2 := (hclose z hz).1
      have h3 := (hclose w hw).1
      have : ‖u₀ z - u₀ w‖ ≤ ‖u z - u₀ z‖ + ‖u w - u₀ w‖ := by
        calc ‖u₀ z - u₀ w‖ = ‖(u w - u₀ w) - (u z - u₀ z)‖ := by rw [huzw]; abel_nf
          _ ≤ ‖u w - u₀ w‖ + ‖u z - u₀ z‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
  · intro v w hvw
    have h0 : fderivWithin ℝ u s z (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hlow := hm z hz (v - w)
    have hdiff : ‖(fderivWithin ℝ u s z - D z) (v - w)‖ ≤ m / 4 * ‖v - w‖ :=
      ((fderivWithin ℝ u s z - D z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hclose z hz).2.trans hδm) (norm_nonneg _))
    rw [ContinuousLinearMap.sub_apply, h0, zero_sub, norm_neg] at hdiff
    have : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Topology

theorem solution {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set F) (hs : IsCompact s) (hsc : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (u₀ : F → E)
    (hu₀ : ContDiffOn ℝ 1 u₀ s) (hinj : InjOn u₀ s)
    (hd : ∀ z ∈ s, Function.Injective (fderivWithin ℝ u₀ s z)) :
    ∃ δ > 0, ∀ u : F → E, DifferentiableOn ℝ u s →
      (∀ z ∈ s, ‖u z - u₀ z‖ ≤ δ ∧ ‖fderivWithin ℝ u s z - fderivWithin ℝ u₀ s z‖ ≤ δ) →
      InjOn u s ∧ ∀ z ∈ s, Function.Injective (fderivWithin ℝ u s z) :=
  exists_injOn_of_norm_fderivWithin_sub_le_aux s hs hsc hsu u₀ hu₀ hinj hd
