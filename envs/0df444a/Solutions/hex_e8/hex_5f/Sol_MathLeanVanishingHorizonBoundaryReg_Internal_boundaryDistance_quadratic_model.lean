-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.boundaryDistance_quadratic_model
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:54.956295+00:00
-- url     : https://prove2.me/submissions/d6c7740d-8926-46e4-8671-3b831771ba39

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
import Theorems.hex_11.hex_a2.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_domainBoundaryDistance_spec
import Theorems.hex_45.hex_9d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_nearest_frontier
import Theorems.hex_21.hex_1d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_tangent_normal
import Theorems.hex_5a.hex_f2.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_infDist_le_norm_sub_radius_of_closedBall_subset
import Theorems.hex_27.hex_04.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_norm_sub_radius_le_infDist_of_ball_subset_compl
import Theorems.hex_b9.hex_3a.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_nearestPoint_eq_add_smul_normal

set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
set_option maxHeartbeats 500000
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 < C ∧
      ∀ x ∈ problem.domain, boundaryDistance problem x < ρ₀ →
        ∃ z ∈ frontier problem.domain, ∃ n : Ambient d, ‖n‖ = 1 ∧
          dist x z = boundaryDistance problem x ∧
          ∀ y ∈ problem.domain ∩ ball x ρ₀,
            |domainBoundaryDistance problem.domain y - positiveNormalPart n (y - z)| ≤
              C * ‖y - x‖ ^ 2 := by
  obtain ⟨hr, _⟩ := problem.twoSidedBallCondition
  refine ⟨problem.ballRadius / 8, 2 / problem.ballRadius, by nlinarith, by positivity, ?_⟩
  intro x hx hxdist
  obtain ⟨z, hz, hzx⟩ := exists_nearest_frontier problem hx
  obtain ⟨n, hn, hIn, hOut⟩ := exists_tangent_normal problem hz
  have hxnormal : x = z + boundaryDistance problem x • n :=
    nearestPoint_eq_add_smul_normal problem hx hzx hn hOut
  refine ⟨z, hz, n, hn, hzx, ?_⟩
  intro y hy
  have hd : 0 < boundaryDistance problem x := (domainBoundaryDistance_spec problem).2.1 x hx
  have hdsmall : boundaryDistance problem x < problem.ballRadius / 8 := hxdist
  let w : Ambient d := y - x
  let q : ℝ := ⟪w, n⟫_ℝ
  let ell : ℝ := boundaryDistance problem x + q
  have hwnorm : ‖w‖ < problem.ballRadius / 8 := by
    simpa [w, dist_eq_norm, norm_sub_rev] using hy.2
  have hqabs : |q| ≤ ‖w‖ := by
    simpa [q, hn] using abs_real_inner_le_norm w n
  have hqLower : -‖w‖ ≤ q := neg_le_of_abs_le hqabs
  have hqUpper : q ≤ ‖w‖ := le_of_abs_le hqabs
  have hcomp : problem.domainᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hdomain : problem.domain = Set.univ := Set.compl_empty_iff.mp h
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
    apply NormedSpace.unbounded_univ ℝ (Ambient d)
    rw [← hdomain]
    exact problem.isBounded_domain
  have hOutClosed : closedBall (z - problem.ballRadius • n) problem.ballRadius ⊆
      problem.domainᶜ := by
    rw [← closure_ball (z - problem.ballRadius • n) hr.ne']
    exact (closure_mono hOut).trans_eq problem.isOpen_domain.isClosed_compl.closure_eq
  have hyOut : y ∉ ball (z - problem.ballRadius • n) problem.ballRadius := by
    intro hymem
    exact (hOut hymem) hy.1
  have hxznormal : x - z = boundaryDistance problem x • n := by
    calc
      x - z = (z + boundaryDistance problem x • n) - z :=
        congrArg (fun t ↦ t - z) hxnormal
      _ = boundaryDistance problem x • n := by module
  have hyzOut : y - (z - problem.ballRadius • n) =
      (problem.ballRadius + boundaryDistance problem x) • n + w := by
    calc
      y - (z - problem.ballRadius • n) =
          (y - x) + (x - z) + problem.ballRadius • n := by abel
      _ = w + boundaryDistance problem x • n + problem.ballRadius • n := by
        rw [hxznormal]
      _ = (problem.ballRadius + boundaryDistance problem x) • n + w := by module
  let Aout : ℝ := ‖(problem.ballRadius + boundaryDistance problem x) • n + w‖
  have hAoutSq : Aout ^ 2 =
      (problem.ballRadius + boundaryDistance problem x) ^ 2 +
        2 * (problem.ballRadius + boundaryDistance problem x) * q + ‖w‖ ^ 2 := by
    dsimp only [Aout]
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_pos (by nlinarith : 0 < problem.ballRadius + boundaryDistance problem x), hn,
      mul_one, real_inner_smul_left]
    rw [← real_inner_comm n w]
    change (problem.ballRadius + boundaryDistance problem x) ^ 2 +
        2 * ((problem.ballRadius + boundaryDistance problem x) * q) + ‖w‖ ^ 2 = _
    ring
  have hAoutNonneg : 0 ≤ Aout := norm_nonneg _
  have hOutLinear : problem.ballRadius + boundaryDistance problem x + q ≤ Aout := by
    calc
      problem.ballRadius + boundaryDistance problem x + q =
          ⟪(problem.ballRadius + boundaryDistance problem x) • n + w, n⟫_ℝ := by
        simp [inner_add_left, real_inner_smul_left, hn, q]
      _ ≤ ‖(problem.ballRadius + boundaryDistance problem x) • n + w‖ * ‖n‖ :=
        real_inner_le_norm _ _
      _ = Aout := by simp [Aout, hn]
  have hOutDiffNonneg : 0 ≤
      Aout - (problem.ballRadius + boundaryDistance problem x) - q := by
    linarith
  have hOutDenom : problem.ballRadius / 2 ≤
      Aout + (problem.ballRadius + boundaryDistance problem x) + q := by
    linarith
  have hOutIdentity :
      (Aout - (problem.ballRadius + boundaryDistance problem x) - q) *
          (Aout + (problem.ballRadius + boundaryDistance problem x) + q) =
        ‖w‖ ^ 2 - q ^ 2 := by
    calc
      (Aout - (problem.ballRadius + boundaryDistance problem x) - q) *
          (Aout + (problem.ballRadius + boundaryDistance problem x) + q) =
          Aout ^ 2 - (problem.ballRadius + boundaryDistance problem x) ^ 2 -
            2 * (problem.ballRadius + boundaryDistance problem x) * q - q ^ 2 := by ring
      _ = ‖w‖ ^ 2 - q ^ 2 := by rw [hAoutSq]; ring
  have hOutProduct : 0 ≤
      (Aout + (problem.ballRadius + boundaryDistance problem x) + q -
          problem.ballRadius / 2) *
        (Aout - (problem.ballRadius + boundaryDistance problem x) - q) :=
    mul_nonneg (sub_nonneg.mpr hOutDenom) hOutDiffNonneg
  have hOutHalf : problem.ballRadius / 2 *
      (Aout - (problem.ballRadius + boundaryDistance problem x) - q) ≤ ‖w‖ ^ 2 := by
    calc
      problem.ballRadius / 2 *
          (Aout - (problem.ballRadius + boundaryDistance problem x) - q) ≤
          (Aout - (problem.ballRadius + boundaryDistance problem x) - q) *
            (Aout + (problem.ballRadius + boundaryDistance problem x) + q) := by
              nlinarith [hOutProduct]
      _ = ‖w‖ ^ 2 - q ^ 2 := hOutIdentity
      _ ≤ ‖w‖ ^ 2 := sub_le_self _ (sq_nonneg q)
  have hOutDiff :
      Aout - (problem.ballRadius + boundaryDistance problem x) - q ≤
        (2 / problem.ballRadius) * ‖w‖ ^ 2 := by
    rw [show (2 / problem.ballRadius) * ‖w‖ ^ 2 =
      (2 * ‖w‖ ^ 2) / problem.ballRadius by ring]
    rw [le_div_iff₀ hr]
    nlinarith [hOutHalf]
  have hDistanceUpper : boundaryDistance problem y - ell ≤
      (2 / problem.ballRadius) * ‖w‖ ^ 2 := by
    have hraw := infDist_le_norm_sub_radius_of_closedBall_subset hr hyOut hOutClosed
    rw [← boundaryDistance] at hraw
    rw [hyzOut] at hraw
    change boundaryDistance problem y ≤ Aout - problem.ballRadius at hraw
    dsimp only [ell]
    linarith
  have hyzIn : y - (z + problem.ballRadius • n) =
      w - (problem.ballRadius - boundaryDistance problem x) • n := by
    calc
      y - (z + problem.ballRadius • n) =
          (y - x) + (x - z) - problem.ballRadius • n := by abel
      _ = w + boundaryDistance problem x • n - problem.ballRadius • n := by
        rw [hxznormal]
      _ = w - (problem.ballRadius - boundaryDistance problem x) • n := by module
  let Ain : ℝ := ‖w - (problem.ballRadius - boundaryDistance problem x) • n‖
  have hAinSq : Ain ^ 2 = ‖w‖ ^ 2 -
      2 * (problem.ballRadius - boundaryDistance problem x) * q +
        (problem.ballRadius - boundaryDistance problem x) ^ 2 := by
    dsimp only [Ain]
    rw [norm_sub_sq_real]
    simp only [real_inner_smul_right, q, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by nlinarith : 0 < problem.ballRadius - boundaryDistance problem x), hn,
      mul_one]
    ring
  have hAinNonneg : 0 ≤ Ain := norm_nonneg _
  have hInLinear : problem.ballRadius - boundaryDistance problem x - q ≤ Ain := by
    have hnormrev : ‖(problem.ballRadius - boundaryDistance problem x) • n - w‖ = Ain := by
      simp [Ain, norm_sub_rev]
    calc
      problem.ballRadius - boundaryDistance problem x - q =
          ⟪(problem.ballRadius - boundaryDistance problem x) • n - w, n⟫_ℝ := by
        simp [inner_sub_left, real_inner_smul_left, hn, q]
      _ ≤ ‖(problem.ballRadius - boundaryDistance problem x) • n - w‖ * ‖n‖ :=
        real_inner_le_norm _ _
      _ = Ain := by rw [hnormrev, hn, mul_one]
  have hInDiffNonneg : 0 ≤
      Ain - (problem.ballRadius - boundaryDistance problem x) + q := by
    linarith
  have hInDenom : problem.ballRadius / 2 ≤
      Ain + (problem.ballRadius - boundaryDistance problem x) - q := by
    linarith
  have hInIdentity :
      (Ain - (problem.ballRadius - boundaryDistance problem x) + q) *
          (Ain + (problem.ballRadius - boundaryDistance problem x) - q) =
        ‖w‖ ^ 2 - q ^ 2 := by
    calc
      (Ain - (problem.ballRadius - boundaryDistance problem x) + q) *
          (Ain + (problem.ballRadius - boundaryDistance problem x) - q) =
          Ain ^ 2 - (problem.ballRadius - boundaryDistance problem x) ^ 2 +
            2 * (problem.ballRadius - boundaryDistance problem x) * q - q ^ 2 := by ring
      _ = ‖w‖ ^ 2 - q ^ 2 := by rw [hAinSq]; ring
  have hInProduct : 0 ≤
      (Ain + (problem.ballRadius - boundaryDistance problem x) - q -
          problem.ballRadius / 2) *
        (Ain - (problem.ballRadius - boundaryDistance problem x) + q) :=
    mul_nonneg (sub_nonneg.mpr hInDenom) hInDiffNonneg
  have hInHalf : problem.ballRadius / 2 *
      (Ain - (problem.ballRadius - boundaryDistance problem x) + q) ≤ ‖w‖ ^ 2 := by
    calc
      problem.ballRadius / 2 *
          (Ain - (problem.ballRadius - boundaryDistance problem x) + q) ≤
          (Ain - (problem.ballRadius - boundaryDistance problem x) + q) *
            (Ain + (problem.ballRadius - boundaryDistance problem x) - q) := by
              nlinarith [hInProduct]
      _ = ‖w‖ ^ 2 - q ^ 2 := hInIdentity
      _ ≤ ‖w‖ ^ 2 := sub_le_self _ (sq_nonneg q)
  have hInDiff : Ain - (problem.ballRadius - boundaryDistance problem x) + q ≤
      (2 / problem.ballRadius) * ‖w‖ ^ 2 := by
    rw [show (2 / problem.ballRadius) * ‖w‖ ^ 2 =
      (2 * ‖w‖ ^ 2) / problem.ballRadius by ring]
    rw [le_div_iff₀ hr]
    nlinarith [hInHalf]
  have hDistanceLower : ell - boundaryDistance problem y ≤
      (2 / problem.ballRadius) * ‖w‖ ^ 2 := by
    have hraw := norm_sub_radius_le_infDist_of_ball_subset_compl (y := y) hcomp
      (by simpa only [compl_compl] using hIn)
    rw [← boundaryDistance] at hraw
    rw [hyzIn] at hraw
    change problem.ballRadius - Ain ≤ boundaryDistance problem y at hraw
    dsimp only [ell]
    linarith
  have hyzNormal : y - z = w + boundaryDistance problem x • n := by
    calc
      y - z = (y - x) + (x - z) := by abel
      _ = w + boundaryDistance problem x • n := by rw [hxznormal]
  have hpositiveNormal : positiveNormalPart n (y - z) = max 0 ell := by
    rw [positiveNormalPart]
    congr 1
    rw [hyzNormal]
    dsimp only [ell, q]
    simp [inner_add_left, real_inner_smul_left, hn]
    ring
  rw [domainBoundaryDistance_problem, hpositiveNormal]
  by_cases hell : 0 ≤ ell
  · rw [max_eq_right hell]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left (le_of_not_ge hell)]
    rw [sub_zero]
    have hdy0 : 0 ≤ boundaryDistance problem y := Metric.infDist_nonneg
    rw [abs_of_nonneg hdy0]
    simpa only [w] using (show boundaryDistance problem y ≤
        (2 / problem.ballRadius) * ‖w‖ ^ 2 by linarith [hDistanceUpper])
end MathLeanVanishingHorizonBoundaryReg.Internal
