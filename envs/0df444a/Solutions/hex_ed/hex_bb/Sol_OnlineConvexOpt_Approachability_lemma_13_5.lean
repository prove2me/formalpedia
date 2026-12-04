-- Prove2me | solution 1 for OnlineConvexOpt.Approachability.lemma_13_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:09:50.273452+00:00
-- url     : https://prove2.me/submissions/2045f617-f3a8-481b-b4c1-d10d32dc63d3

import Mathlib
import Definitions.hex_11.hex_ab.Def_OnlineConvexOpt_Approachability_supportFun

open scoped InnerProductSpace

open OnlineConvexOpt.Approachability in
theorem solution {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsClosed S)
    (hSb : Bornology.IsBounded S) (hSc : Convex ℝ S) (hSne : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin d)) :
    IsGreatest ((fun w => ⟪w, v⟫_ℝ - supportFun S w) '' Metric.closedBall 0 1)
      (Metric.infDist v S) := by
  have : Nonempty S := hSne.to_subtype
  obtain ⟨R, hR⟩ := hSb.exists_norm_le
  have hbdd : ∀ w : EuclideanSpace ℝ (Fin d),
      BddAbove (Set.range fun s : S => ⟪w, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
    intro w
    refine ⟨‖w‖ * R, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hR s s.2) (norm_nonneg _))
  have hle : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪w, v⟫_ℝ - supportFun S w ≤ Metric.infDist v S := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [Metric.le_infDist hSne]
    intro y hy
    have h1 : ⟪w, y⟫_ℝ ≤ supportFun S w :=
      le_ciSup (f := fun s : S => ⟪w, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) (hbdd w) ⟨y, hy⟩
    have h2 : ⟪w, v - y⟫_ℝ ≤ ‖v - y‖ :=
      (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (v - y)])
    rw [inner_sub_right] at h2
    rw [dist_eq_norm]
    linarith
  refine ⟨?_, fun x ⟨w, hw, hx⟩ => hx ▸ hle w hw⟩
  obtain ⟨p, hpS, hp⟩ := (Metric.isCompact_of_isClosed_isBounded hS hSb).exists_infDist_eq_dist hSne v
  rw [dist_eq_norm] at hp
  have hvar : ∀ s ∈ S, ⟪v - p, s - p⟫_ℝ ≤ 0 := by
    refine (norm_eq_iInf_iff_real_inner_le_zero hSc hpS).1 ?_
    rw [← hp, Metric.infDist_eq_iInf]
    simp only [dist_eq_norm]
  by_cases hvp : v - p = 0
  · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp only [inner_zero_left, supportFun, ciSup_const]
    rw [hp, hvp, norm_zero, sub_zero]
  · have hn : 0 < ‖v - p‖ := norm_pos_iff.2 hvp
    set w := ‖v - p‖⁻¹ • (v - p) with hw
    refine ⟨w, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hw, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']
    · refine le_antisymm (hle w ?_) ?_
      · rw [mem_closedBall_zero_iff, hw, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn.ne']
      · have hsup : supportFun S w ≤ ⟪w, p⟫_ℝ := by
          refine ciSup_le fun s => ?_
          have := hvar s s.2
          rw [inner_sub_right] at this
          rw [hw, real_inner_smul_left, real_inner_smul_left]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn.le)
        have hwv : ⟪w, v - p⟫_ℝ = ‖v - p‖ := by
          rw [hw, real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp
        rw [inner_sub_right] at hwv
        simp only
        rw [hp]
        linarith
