-- Prove2me | solution 1 for Noba2018.Periodic.expected_uniform_left_source_mesh_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T01:41:01.744393+00:00
-- url     : https://prove2.me/submissions/6b520c32-657d-4967-a0fa-9b70d29fb4f7

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto
import Theorems.hex_26.hex_e2.Thm_Noba2018_Periodic_closed_stopped_source_mesh_integral_tendsto

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem measurable_right_mesh_index_aux13 {Ω : Type*} [MeasurableSpace Ω]
    (u : ℕ → ℝ≥0) (hu : Monotone u) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (hCover : ∀ ω, ∃ i, θ ω ≤ u i) :
    Measurable (fun ω => rightMeshIndex u (θ ω) (hCover ω)) := by
  apply measurable_of_Iic
  intro i
  have E : (fun ω => rightMeshIndex u (θ ω) (hCover ω)) ⁻¹' Iic i = θ ⁻¹' Iic (u i) := by
    ext ω
    change rightMeshIndex u (θ ω) (hCover ω) ≤ i ↔ θ ω ≤ u i
    exact ⟨fun h => (rightMeshIndex_spec _ _ _).trans (hu h), rightMeshIndex_le _ _ _⟩
  rw [E]
  exact hθ measurableSet_Iic

noncomputable def leftMeshTimeAuxNoba13 (u : ℕ → ℝ≥0) (hCover : ∀ t, ∃ i, t ≤ u i)
    (t : ℝ≥0) : ℝ≥0 :=
  u (rightMeshIndex u t (hCover t)-1)

private theorem measurable_left_mesh_time_aux13 (u : ℕ → ℝ≥0) (hu : Monotone u)
    (hCover : ∀ t, ∃ i, t ≤ u i) :
    Measurable (leftMeshTimeAuxNoba13 u hCover) :=
  (measurable_of_countable (fun n : ℕ => u (n-1))).comp
    (measurable_right_mesh_index_aux13 u hu id measurable_id hCover)

private theorem left_mesh_time_strict_and_tends_to_aux13
    (u : ℕ → ℕ → ℝ≥0) (hCover : ∀ m t, ∃ i, t ≤ u m i)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (t : ℝ≥0) (ht : 0 < t) :
    (∀ m, leftMeshTimeAuxNoba13 (u m) (hCover m) t < t) ∧
      Tendsto (fun m => leftMeshTimeAuxNoba13 (u m) (hCover m) t) atTop (𝓝[<] t) := by
  let c := fun m => rightMeshIndex (u m) t (hCover m t)-1
  have hc (m : ℕ) : u m (c m) < t ∧ t ≤ u m (c m+1) := by
    have H := rightMeshIndex_epoch_cell (u m) (hu m) (hu0 m) t ht (hCover m t)
    exact ⟨H.1,H.2.1⟩
  exact ⟨fun m => (hc m).1,(right_closed_cell_endpoints_tendsto u Δ hΔ hWidth t c hc).1⟩

private theorem finite_left_mesh_step_value_aux13
    (u : ℕ → ℝ≥0) (hCover : ∀ t, ∃ i, t ≤ u i)
    (hu : StrictMono u) (hu0 : u 0 = 0) (N : ℕ)
    (t : ℝ≥0) (ht : t ∈ Ioc 0 (u N)) (F : ℕ → ℝ) :
    F (rightMeshIndex u t (hCover t)-1) =
      ∑ i ∈ Finset.range N, (Ioc (u i) (u (i+1))).indicator (1 : ℝ≥0 → ℝ) t * F i := by
  let k := rightMeshIndex u t (hCover t)-1
  have H := rightMeshIndex_epoch_cell u hu hu0 t ht.1 (hCover t)
  have hk : k<N := by
    have hk' : rightMeshIndex u t (hCover t) ≤ N := rightMeshIndex_le _ _ _ ht.2
    have hpos : 0 < rightMeshIndex u t (hCover t) := by
      by_contra! h
      have hh := rightMeshIndex_spec u t (hCover t)
      have he : rightMeshIndex u t (hCover t) = 0 := by omega
      rw [he,hu0] at hh
      exact (not_le_of_gt ht.1) hh
    dsimp [k]
    omega
  symm
  rw [Finset.sum_eq_single k]
  · have hI : t ∈ Ioc (u k) (u (k+1)) := ⟨H.1,H.2.1⟩
    rw [Set.indicator_of_mem hI,Pi.one_apply,one_mul]
  · intro j hj hjk
    have hn : t ∉ Ioc (u j) (u (j+1)) := fun h => hjk (H.2.2 _ h.1 h.2)
    rw [Set.indicator_of_notMem hn,zero_mul]
  · exact fun hn => False.elim (hn (Finset.mem_range.2 hk))

end Noba2018.Periodic

open Noba2018.Periodic


theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : ∀ t, Measurable (U t))
    (q R : ℝ) (hq : 0 ≤ q) (G : ℝ → ℝ)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hBand : ∀ ω s, s < θ ω → U s ω ∈ Icc 0 R)
    (hV : ∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (u : ℕ → ℕ → ℝ≥0) (Δ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m t, ∃ i, t ≤ u m i) (hH : ∀ m, u m (K m) = H)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hWidth : ∀ m i, u m (i+1) = u m i+Δ m) (hΔ : Tendsto Δ atTop (𝓝 0)) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let F := fun m i ω =>
      if u m i < θ ω then Real.exp (-q*(u m i : ℝ)) * G (U (u m i) ω) else 0
    Tendsto (fun m => ∑ i ∈ Finset.range (K m), (Δ m : ℝ) * (∫ ω, F m i ω ∂P)) atTop
      (𝓝 (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P))) := by
  show Tendsto (fun m => ∑ i ∈ Finset.range (K m), (Δ m : ℝ) *
      (∫ ω, (if u m i < θ ω then Real.exp (-q * (u m i : ℝ)) * G (U (u m i) ω) else 0) ∂P))
    atTop (𝓝 (∫ p : ℝ≥0 × Ω,
      if p.1 ≤ θ p.2 then Real.exp (-q * (p.1 : ℝ)) * G (V p.1 p.2) else 0
        ∂((((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal).prod P)))
  set μ0 : Measure ℝ≥0 := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal with hμ0
  set ℓ : ℕ → ℝ≥0 → ℝ≥0 := fun m => leftMeshTimeAuxNoba13 (u m) (hCover m) with hℓ
  set F : ℕ → ℕ → Ω → ℝ := fun m i ω =>
    if u m i < θ ω then Real.exp (-q * (u m i : ℝ)) * G (U (u m i) ω) else 0 with hF
  haveI : IsFiniteMeasure μ0 := by
    rw [hμ0]
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hae0 : ∀ᵐ t ∂μ0, t ∈ Ioc 0 H := by
    have h := nnreal_physical_window_ae_closed_and_positive H
    dsimp only at h
    rwa [← hμ0] at h
  have hae_time : ∀ᵐ p ∂(μ0.prod P), p.1 ∈ Ioc 0 H := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)]
    filter_upwards [hae0] with t ht
    exact ae_of_all _ fun _ => ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  have hbound : ∀ ω s, s < θ ω → ‖Real.exp (-q * (s : ℝ)) * G (U s ω)‖ ≤ max C 0 := by
    intro ω s hs
    have hmem := hBand ω s hs
    have hexp : Real.exp (-q * (s : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : (0 : ℝ) ≤ q * (s : ℝ) := mul_nonneg hq s.2
      linarith
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-q * (s : ℝ)) * ‖G (U s ω)‖ ≤ 1 * max C 0 :=
          mul_le_mul hexp (le_trans (hC _ hmem) (le_max_left _ _)) (norm_nonneg _) (by norm_num)
      _ = max C 0 := one_mul _
  have hFmeas : ∀ m i, Measurable (F m i) := by
    intro m i
    have hs : MeasurableSet {ω | u m i < θ ω} := hθ measurableSet_Ioi
    have hm : Measurable (fun ω => Real.exp (-q * (u m i : ℝ)) * G (U (u m i) ω)) :=
      measurable_const.mul (hGm.comp (hU _))
    have hfeq : F m i = {ω | u m i < θ ω}.piecewise
        (fun ω => Real.exp (-q * (u m i : ℝ)) * G (U (u m i) ω)) 0 := by
      funext ω
      by_cases h : u m i < θ ω <;> simp [hF, h, Set.piecewise]
    rw [hfeq]
    exact hm.piecewise hs measurable_const
  have hFint : ∀ m i, Integrable (F m i) P := by
    intro m i
    refine Integrable.of_bound (hFmeas m i).aestronglyMeasurable (max C 0) (ae_of_all _ fun ω => ?_)
    by_cases h : u m i < θ ω
    · show ‖(if u m i < θ ω then Real.exp (-q * (u m i : ℝ)) * G (U (u m i) ω) else 0)‖ ≤ max C 0
      rw [if_pos h]
      exact hbound ω (u m i) h
    · show ‖(if u m i < θ ω then Real.exp (-q * (u m i : ℝ)) * G (U (u m i) ω) else (0 : ℝ))‖ ≤ max C 0
      rw [if_neg h]
      simp
  have hae_step : ∀ m, (fun p : ℝ≥0 × Ω => if ℓ m p.1 < θ p.2 then
        Real.exp (-q * ((ℓ m p.1 : ℝ≥0) : ℝ)) * G (U (ℓ m p.1) p.2) else 0)
      =ᵐ[μ0.prod P] (fun p : ℝ≥0 × Ω => ∑ i ∈ Finset.range (K m),
        (Ioc (u m i) (u m (i + 1))).indicator (1 : ℝ≥0 → ℝ) p.1 * F m i p.2) := by
    intro m
    filter_upwards [hae_time] with p hp
    have ht : p.1 ∈ Ioc 0 (u m (K m)) := ⟨hp.1, by rw [hH m]; exact hp.2⟩
    have hstep := finite_left_mesh_step_value_aux13 (u m) (hCover m) (hu m) (hu0 m) (K m) p.1 ht
      (fun i => F m i p.2)
    exact hstep
  have hEq : ∀ m, (∫ p : ℝ≥0 × Ω, (if ℓ m p.1 < θ p.2 then
        Real.exp (-q * ((ℓ m p.1 : ℝ≥0) : ℝ)) * G (U (ℓ m p.1) p.2) else 0) ∂(μ0.prod P))
      = ∑ i ∈ Finset.range (K m), (Δ m : ℝ) * ∫ ω, F m i ω ∂P := by
    intro m
    rw [integral_congr_ae (hae_step m),
      finite_source_mesh_integral_eq μ0 (u m) (K m) (fun i => F m i) (fun i _ => hFint m i)]
    apply Finset.sum_congr rfl
    intro i hi
    have hiK : i < K m := Finset.mem_range.1 hi
    have hle1 : u m i ≤ u m (i + 1) := (hu m).monotone (Nat.le_succ i)
    have hle2 : u m (i + 1) ≤ H := by
      rw [← hH m]
      exact (hu m).monotone hiK
    have hlen : μ0.real (Ioc (u m i) (u m (i + 1))) = (Δ m : ℝ) := by
      have h := nnreal_physical_window_right_closed_cell_length H (u m i) (u m (i + 1)) hle1 hle2
      dsimp only at h
      rw [← hμ0] at h
      rw [h, hWidth m i, NNReal.coe_add, add_sub_cancel_left]
    rw [hlen]
  have hStepMeas : ∀ m, AEStronglyMeasurable (fun p : ℝ≥0 × Ω => if ℓ m p.1 < θ p.2 then
      Real.exp (-q * ((ℓ m p.1 : ℝ≥0) : ℝ)) * G (U (ℓ m p.1) p.2) else 0) (μ0.prod P) := by
    intro m
    refine AEStronglyMeasurable.congr ?_ (hae_step m).symm
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
      ((hFmeas m i).comp measurable_snd)
  have hℓprop : ∀ t, 0 < t → (∀ m, ℓ m t < t) ∧ Tendsto (fun m => ℓ m t) atTop (𝓝[<] t) := by
    intro t ht
    exact left_mesh_time_strict_and_tends_to_aux13 u hCover hu hu0 Δ hΔ
      (fun m i => (hWidth m i).le) t ht
  have hae_pos : ∀ᵐ p ∂(μ0.prod P), 0 < p.1 := by
    filter_upwards [hae_time] with p hp using hp.1
  have hae_band : ∀ᵐ p ∂(μ0.prod P), ∀ s < θ p.2, U s p.2 ∈ Icc 0 R :=
    ae_of_all _ fun p s hs => hBand p.2 s hs
  have hae_V : ∀ᵐ p ∂(μ0.prod P), Tendsto (U · p.2) (𝓝[<] p.1) (𝓝 (V p.1 p.2)) := by
    filter_upwards [hae_time] with p hp using hV p.2 p.1 hp.1
  have hlim := closed_stopped_source_mesh_integral_tendsto (μ0.prod P) hae_pos θ U V q R hq G hG
    hae_band hae_V ℓ (fun m t ht => (hℓprop t ht).1 m) (fun t ht => (hℓprop t ht).2) hStepMeas
  exact Filter.Tendsto.congr hEq hlim
