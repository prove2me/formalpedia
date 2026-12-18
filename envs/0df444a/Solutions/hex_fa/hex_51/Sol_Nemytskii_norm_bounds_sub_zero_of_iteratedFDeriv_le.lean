-- Prove2me | solution 1 for Nemytskii.norm_bounds_sub_zero_of_iteratedFDeriv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-17T22:11:06.123408+00:00
-- url     : https://prove2.me/submissions/09b32e77-31c9-48e3-853c-a544aa7f0816

import Mathlib
import Theorems.hex_07.hex_14.Thm_Nemytskii_norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le
import Theorems.hex_ac.hex_02.Thm_Nemytskii_norm_sub_sub_add_le_of_iteratedFDeriv_two_le

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal
open Metric Set Filter Topology
open scoped ContDiff

/-!
# SUP f36a28cd: pointwise bounds for `a ↦ f (p, a) - f (p, 0)`
-/


namespace Nemytskii

lemma norm_pair_sub_left {Λ E : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup E] (p : Λ)
    (a b : E) : ‖((p, a) : Λ × E) - (p, b)‖ = ‖a - b‖ := by
  simp [Prod.norm_def]

lemma norm_pair_sub_right {Λ E : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup E] (p q : Λ)
    (a : E) : ‖((p, a) : Λ × E) - (q, a)‖ = ‖p - q‖ := by
  simp [Prod.norm_def]

lemma norm_pair_zero_right {Λ E : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup E] (p : Λ) :
    ‖((p, 0) : Λ × E)‖ = ‖p‖ := by
  simp [Prod.norm_def]

lemma norm_pair_zero_left {Λ E : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup E] (a : E) :
    ‖((0, a) : Λ × E)‖ = ‖a‖ := by
  simp [Prod.norm_def]

theorem norm_bounds_sub_zero_of_iteratedFDeriv_le_aux {Λ E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set Λ} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {f : Λ × E → F} (hf : ContDiffOn ℝ 3 f (S ×ˢ B)) {K : ℝ}
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ k f w‖ ≤ K)
    (h0 : (0 : E) ∈ B) {p dp : Λ} {a da : E} (hp : p ∈ S) (ha : a ∈ B) :
    ‖f (p, a) - f (p, 0)‖ ≤ K * ‖a‖ ∧
      ‖fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0)‖ ≤ K * ‖a‖ * ‖dp‖ + K * ‖da‖ ∧
      (p + dp ∈ S → a + da ∈ B → ‖(f (p + dp, a + da) - f (p + dp, 0)) - (f (p, a) - f (p, 0)) -
          (fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0))‖ ≤
        K * ‖dp‖ ^ 2 * ‖a‖ + K * ‖da‖ ^ 2 + K * ‖dp‖ * ‖da‖) := by
  have hO : IsOpen (S ×ˢ B) := hS.prod hB
  have hOc : Convex ℝ (S ×ˢ B) := hSc.prod hBc
  have hd : ∀ w ∈ S ×ˢ B, DifferentiableAt ℝ f w := fun w hw =>
    ((hf.differentiableOn (by norm_num)) w hw).differentiableAt (hO.mem_nhds hw)
  have hb1 : ∀ w ∈ S ×ˢ B, ‖fderiv ℝ f w‖ ≤ K := by
    intro w hw
    rw [← norm_iteratedFDeriv_one]; exact hK 1 le_rfl (by norm_num) w hw
  have hb2 : ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ 2 f w‖ ≤ K := fun w hw =>
    hK 2 (by norm_num) (by norm_num) w hw
  have hb3 : ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ 2 (fderiv ℝ f) w‖ ≤ K := by
    intro w hw
    rw [norm_iteratedFDeriv_fderiv]; exact hK 3 (by norm_num) le_rfl w hw
  have hf2 : ContDiffOn ℝ 2 f (S ×ˢ B) := hf.of_le (by norm_num)
  have hΦ : ContDiffOn ℝ 2 (fderiv ℝ f) (S ×ˢ B) := hf.fderiv_of_isOpen hO (by norm_num)
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hb1 (p, a) ⟨hp, ha⟩)
  have mem : ∀ {q : Λ} {b : E}, q ∈ S → b ∈ B → (q, b) ∈ S ×ˢ B := fun hq hb => ⟨hq, hb⟩
  have TL := fun {x y : Λ × E} (hx : x ∈ S ×ˢ B) (hy : y ∈ S ×ˢ B) =>
    norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le hO hOc hf2 hb2 hx hy
  -- L1
  have L1 : ‖f (p, a) - f (p, 0)‖ ≤ K * ‖a‖ := by
    have := hOc.norm_image_sub_le_of_norm_fderiv_le hd hb1 (mem hp h0) (mem hp ha)
    rwa [norm_pair_sub_left, sub_zero] at this
  -- Lipschitz in `a` at fixed `p`
  have lipa : ‖fderiv ℝ f (p, a) - fderiv ℝ f (p, 0)‖ ≤ K * ‖a‖ := by
    have := (TL (mem hp h0) (mem hp ha)).1
    rwa [norm_pair_sub_left, sub_zero] at this
  have L2 : ‖fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0)‖ ≤
      K * ‖a‖ * ‖dp‖ + K * ‖da‖ := by
    have hsplit : fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0) =
        (fderiv ℝ f (p, a) - fderiv ℝ f (p, 0)) (dp, 0) + fderiv ℝ f (p, a) (0, da) := by
      rw [ContinuousLinearMap.sub_apply, show ((dp, da) : Λ × E) = (dp, 0) + (0, da) by simp,
        map_add]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_pair_zero_right]
      exact mul_le_mul_of_nonneg_right lipa (norm_nonneg _)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_pair_zero_left]
      exact mul_le_mul_of_nonneg_right (hb1 _ (mem hp ha)) (norm_nonneg _)
  refine ⟨L1, L2, fun hp' ha' => ?_⟩
  -- R2: the `a`-increment at `p + dp`
  have R2 : ‖f (p + dp, a + da) - f (p + dp, a) - fderiv ℝ f (p, a) (0, da)‖ ≤
      K * ‖da‖ ^ 2 + K * ‖dp‖ * ‖da‖ := by
    have t1 := (TL (mem hp' ha) (mem hp' ha')).2
    have t2 := (TL (mem hp ha) (mem hp' ha)).1
    have e1 : ((p + dp, a + da) : Λ × E) - (p + dp, a) = (0, da) := by simp
    rw [e1, norm_pair_zero_left] at t1
    rw [norm_pair_sub_right, add_sub_cancel_left] at t2
    have hid : f (p + dp, a + da) - f (p + dp, a) - fderiv ℝ f (p, a) (0, da) =
        (f (p + dp, a + da) - f (p + dp, a) - fderiv ℝ f (p + dp, a) (0, da)) +
          (fderiv ℝ f (p + dp, a) - fderiv ℝ f (p, a)) (0, da) := by
      rw [ContinuousLinearMap.sub_apply]; abel
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add t1 ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_pair_zero_left]
    exact mul_le_mul_of_nonneg_right t2 (norm_nonneg _)
  -- R1: the `p`-increment, with cancellation at `a = 0`
  set L : Λ × E →L[ℝ] F := fderiv ℝ f (p, a) - fderiv ℝ f (p, 0) with hL
  have R1 : ‖(f (p + dp, a) - f (p, a) - fderiv ℝ f (p, a) (dp, 0)) -
      (f (p + dp, 0) - f (p, 0) - fderiv ℝ f (p, 0) (dp, 0))‖ ≤ K * ‖dp‖ ^ 2 * ‖a‖ := by
    have hseg : segment ℝ p (p + dp) ⊆ S := hSc.segment_subset hp hp'
    have hk : ∀ q ∈ segment ℝ p (p + dp), HasFDerivWithinAt
        (fun q => f (q, a) - f (q, 0) - L (q, 0))
        ((fderiv ℝ f (q, a)).comp (ContinuousLinearMap.inl ℝ Λ E) -
          (fderiv ℝ f (q, 0)).comp (ContinuousLinearMap.inl ℝ Λ E) -
            L.comp (ContinuousLinearMap.inl ℝ Λ E)) (segment ℝ p (p + dp)) q := by
      intro q hq
      have hq' := hseg hq
      have h1 : HasFDerivAt (fun q => f (q, a))
          ((fderiv ℝ f (q, a)).comp (ContinuousLinearMap.inl ℝ Λ E)) q :=
        (hd _ (mem hq' ha)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q a)
      have h2 : HasFDerivAt (fun q => f (q, 0))
          ((fderiv ℝ f (q, 0)).comp (ContinuousLinearMap.inl ℝ Λ E)) q :=
        (hd _ (mem hq' h0)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q (0 : E))
      have h3 : HasFDerivAt (fun q => L (q, 0)) (L.comp (ContinuousLinearMap.inl ℝ Λ E)) q :=
        (L.comp (ContinuousLinearMap.inl ℝ Λ E)).hasFDerivAt
      exact ((h1.sub h2).sub h3).hasFDerivWithinAt
    have hkb : ∀ q ∈ segment ℝ p (p + dp),
        ‖(fderiv ℝ f (q, a)).comp (ContinuousLinearMap.inl ℝ Λ E) -
          (fderiv ℝ f (q, 0)).comp (ContinuousLinearMap.inl ℝ Λ E) -
            L.comp (ContinuousLinearMap.inl ℝ Λ E)‖ ≤ K * ‖dp‖ * ‖a‖ := by
      intro q hq
      have hq' := hseg hq
      have hr := norm_sub_sub_add_le_of_iteratedFDeriv_two_le hS hSc hB hBc hΦ hb3 hp hq' h0 ha
      rw [sub_zero] at hr
      have hqp : ‖q - p‖ ≤ ‖dp‖ := by
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
        have : s • p + t • (p + dp) - p = t • dp := by
          rw [show s = 1 - t by linarith, sub_smul, one_smul, smul_add]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hid : (fderiv ℝ f (q, a)).comp (ContinuousLinearMap.inl ℝ Λ E) -
          (fderiv ℝ f (q, 0)).comp (ContinuousLinearMap.inl ℝ Λ E) -
            L.comp (ContinuousLinearMap.inl ℝ Λ E) =
          (fderiv ℝ f (q, a) - fderiv ℝ f (q, 0) - fderiv ℝ f (p, a) + fderiv ℝ f (p, 0)).comp
            (ContinuousLinearMap.inl ℝ Λ E) := by
        rw [hL]; ext v <;> simp <;> abel
      rw [hid]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Λ E)
        (norm_nonneg _)).trans ?_
      rw [mul_one]
      refine hr.trans ?_
      have : K * ‖q - p‖ ≤ K * ‖dp‖ := mul_le_mul_of_nonneg_left hqp hK0
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have := (convex_segment p (p + dp)).norm_image_sub_le_of_norm_hasFDerivWithin_le hk hkb
      (left_mem_segment ℝ p (p + dp)) (right_mem_segment ℝ p (p + dp))
    rw [add_sub_cancel_left] at this
    have hLs : L (p + dp, 0) = L (p, 0) + L (dp, 0) := by
      rw [← map_add]; simp
    have hid : (f (p + dp, a) - f (p, a) - fderiv ℝ f (p, a) (dp, 0)) -
        (f (p + dp, 0) - f (p, 0) - fderiv ℝ f (p, 0) (dp, 0)) =
        (f (p + dp, a) - f (p + dp, 0) - L (p + dp, 0)) - (f (p, a) - f (p, 0) - L (p, 0)) := by
      rw [hLs]
      simp only [hL, ContinuousLinearMap.sub_apply]
      abel
    rw [hid]
    refine this.trans (le_of_eq ?_)
    ring
  have hid : (f (p + dp, a + da) - f (p + dp, 0)) - (f (p, a) - f (p, 0)) -
      (fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0)) =
      ((f (p + dp, a) - f (p, a) - fderiv ℝ f (p, a) (dp, 0)) -
        (f (p + dp, 0) - f (p, 0) - fderiv ℝ f (p, 0) (dp, 0))) +
      (f (p + dp, a + da) - f (p + dp, a) - fderiv ℝ f (p, a) (0, da)) := by
    rw [show ((dp, da) : Λ × E) = (dp, 0) + (0, da) by simp, map_add]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  linarith [R1, R2]

end Nemytskii

open Nemytskii

theorem solution {Λ E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set Λ} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {f : Λ × E → F} (hf : ContDiffOn ℝ 3 f (S ×ˢ B)) {K : ℝ}
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ k f w‖ ≤ K)
    (h0 : (0 : E) ∈ B) {p dp : Λ} {a da : E} (hp : p ∈ S) (ha : a ∈ B) :
    ‖f (p, a) - f (p, 0)‖ ≤ K * ‖a‖ ∧
      ‖fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0)‖ ≤ K * ‖a‖ * ‖dp‖ + K * ‖da‖ ∧
      (p + dp ∈ S → a + da ∈ B → ‖(f (p + dp, a + da) - f (p + dp, 0)) - (f (p, a) - f (p, 0)) -
          (fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0))‖ ≤
        K * ‖dp‖ ^ 2 * ‖a‖ + K * ‖da‖ ^ 2 + K * ‖dp‖ * ‖da‖) :=
  by apply Nemytskii.norm_bounds_sub_zero_of_iteratedFDeriv_le_aux <;> assumption
