-- Prove2me | solution 1 for FiniteEnergyPlane.hasFDerivWithinAt_of_tendstoUniformlyOn_convex
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T08:55:14.797634+00:00
-- url     : https://prove2.me/submissions/cc2ff9a6-1618-42c8-8549-a3a4dc31d0ac

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.UniformSpace.UniformApproximation



namespace FiniteEnergyPlane

open Metric Filter Topology Set

theorem hasFDerivWithinAt_of_tendstoUniformlyOn_convex_aux {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set X} (hs : Convex ℝ s)
    (F : ℕ → X → Z) (G : ℕ → X → X →L[ℝ] Z)
    (hF : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (F ν) (G ν x) s x) (hG : ∀ ν, ContinuousOn (G ν) s)
    (f : X → Z) (g : X → X →L[ℝ] Z) (hf : ∀ x ∈ s, Tendsto (fun ν => F ν x) atTop (𝓝 (f x)))
    (hg : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn G g atTop K) :
    ContinuousOn g s ∧ ∀ x ∈ s, HasFDerivWithinAt f (g x) s x := by
  have hcont : ContinuousOn g s := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hne
    push_neg at hne
    choose y hys hyd hyg using fun n : ℕ => hne (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hyt : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => (hyd n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    set K := insert x (range y)
    have hKs : K ⊆ s := insert_subset hx (range_subset_iff.2 hys)
    have hKc : IsCompact K := hyt.isCompact_insert_range
    have hgK : ContinuousOn g K :=
      (hg K hKs hKc).continuousOn (Frequently.of_forall fun ν => (hG ν).mono hKs)
    have h1 : Tendsto (fun n => g (y n)) atTop (𝓝 (g x)) :=
      (hgK x (mem_insert x _)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hyt, Eventually.of_forall fun n => mem_insert_of_mem _ ⟨n, rfl⟩⟩)
    have h2 := (tendsto_iff_dist_tendsto_zero.1 h1).eventually (gt_mem_nhds hε)
    obtain ⟨n, hn⟩ := h2.exists
    exact absurd hn (not_lt.2 (hyg n))
  refine ⟨hcont, fun x hx => ?_⟩
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / 3 := by positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hcont x hx) (c / 3) hε
  have hmem : s ∩ ball x δ ∈ 𝓝[s] x := inter_mem_nhdsWithin s (ball_mem_nhds x hδ)
  filter_upwards [hmem] with y hy
  obtain ⟨hys, hyd⟩ := hy
  set S := segment ℝ x y
  have hSs : S ⊆ s := hs.segment_subset hx hys
  have hSc : IsCompact S := by
    rw [show S = _ from segment_eq_image_lineMap ℝ x y]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  have hxS : x ∈ S := left_mem_segment ℝ x y
  have hyS : y ∈ S := right_mem_segment ℝ x y
  have hSg : ∀ w ∈ S, ‖g w - g x‖ < c / 3 := by
    intro w hw
    rw [← dist_eq_norm]
    refine hδg (hSs hw) ?_
    have : dist w x ≤ dist y x := by
      have := dist_add_dist_of_mem_segment hw
      rw [dist_comm w x, dist_comm y x]; linarith [dist_nonneg (x := w) (y := y)]
    exact lt_of_le_of_lt this (mem_ball.1 hyd)
  have hunif := Metric.tendstoUniformlyOn_iff.1 (hg S hSs hSc) (c / 3) hε
  -- bound for each large `ν`
  have hbd : ∀ᶠ ν in atTop, ‖F ν y - F ν x - G ν x (y - x)‖ ≤ c * ‖y - x‖ := by
    filter_upwards [hunif] with ν hν
    have hder : ∀ w ∈ S, HasFDerivWithinAt (fun w => F ν w - G ν x w) (G ν w - G ν x) S w :=
      fun w hw => ((hF ν w (hSs hw)).mono hSs).sub (G ν x).hasFDerivWithinAt
    have hb : ∀ w ∈ S, ‖G ν w - G ν x‖ ≤ c := by
      intro w hw
      have h1 := hν w hw
      have h2 := hν x hxS
      rw [dist_eq_norm] at h1 h2
      calc ‖G ν w - G ν x‖ = ‖(g w - g x) - (g w - G ν w) + (g x - G ν x)‖ := by congr 1; abel
        _ ≤ ‖(g w - g x) - (g w - G ν w)‖ + ‖g x - G ν x‖ := norm_add_le _ _
        _ ≤ ‖g w - g x‖ + ‖g w - G ν w‖ + ‖g x - G ν x‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ c / 3 + c / 3 + c / 3 := add_le_add (add_le_add (hSg w hw).le h1.le) h2.le
        _ = c := by ring
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb (convex_segment x y) hxS hyS
    have heq : F ν y - G ν x y - (F ν x - G ν x x) = F ν y - F ν x - G ν x (y - x) := by
      rw [map_sub]; abel
    rwa [heq] at this
  have hlim : Tendsto (fun ν => ‖F ν y - F ν x - G ν x (y - x)‖) atTop
      (𝓝 ‖f y - f x - g x (y - x)‖) := by
    have hGx : Tendsto (fun ν => G ν x) atTop (𝓝 (g x)) :=
      (hg {x} (by simpa using hx) isCompact_singleton).tendsto_at (mem_singleton x)
    exact (((hf y hys).sub (hf x hx)).sub
      ((continuous_eval_const (y - x)).tendsto _ |>.comp hGx)).norm
  exact le_of_tendsto hlim hbd

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set

theorem solution {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set X} (hs : Convex ℝ s)
    (F : ℕ → X → Z) (G : ℕ → X → X →L[ℝ] Z)
    (hF : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (F ν) (G ν x) s x) (hG : ∀ ν, ContinuousOn (G ν) s)
    (f : X → Z) (g : X → X →L[ℝ] Z) (hf : ∀ x ∈ s, Tendsto (fun ν => F ν x) atTop (𝓝 (f x)))
    (hg : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn G g atTop K) :
    ContinuousOn g s ∧ ∀ x ∈ s, HasFDerivWithinAt f (g x) s x :=
  hasFDerivWithinAt_of_tendstoUniformlyOn_convex_aux hs F G hF hG f g hf hg
