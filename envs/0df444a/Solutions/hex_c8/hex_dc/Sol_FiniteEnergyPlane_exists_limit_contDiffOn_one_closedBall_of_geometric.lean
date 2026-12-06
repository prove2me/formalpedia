-- Prove2me | solution 1 for FiniteEnergyPlane.exists_limit_contDiffOn_one_closedBall_of_geometric
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:50:00.841595+00:00
-- url     : https://prove2.me/submissions/99287dfa-d835-4242-b275-f85d8190d8bf

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Theorems.hex_47.hex_49.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Basic



/-! LIM `exists_limit_contDiffOn_one_closedBall_of_geometric` c8dcf284: glue. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Plumbing: a sequence with geometric increments converges to its `limUnder`, at geometric rate. -/
theorem lim_geom_aux {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [Nonempty X] (u : ℕ → X) (b : ℝ)
    (h : ∀ n, dist (u n) (u (n + 1)) ≤ b * 2⁻¹ ^ n) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧ ∀ n, dist (u n) (limUnder atTop u) ≤ 2 * b * 2⁻¹ ^ n := by
  have h' : ∀ n, dist (u n) (u (n + 1)) ≤ (2 * b) / 2 / 2 ^ n := fun n => by
    convert h n using 1; rw [inv_pow]; ring
  have hc : CauchySeq u := cauchySeq_of_le_geometric_two (C := 2 * b) h'
  have ht := hc.tendsto_limUnder
  refine ⟨ht, fun n => ?_⟩
  have := dist_le_of_le_geometric_two_of_tendsto (C := 2 * b) h' ht n
  convert this using 1; rw [inv_pow]; ring

/-- Plumbing: a uniform geometric bound gives uniform convergence. -/
theorem tendstoUniformlyOn_of_dist_le_geom_aux {α X : Type*} [PseudoMetricSpace X] (s : Set α)
    (b : ℝ) (F : ℕ → α → X) (G : α → X) (hFG : ∀ z ∈ s, ∀ n, dist (F n z) (G z) ≤ 2 * b * 2⁻¹ ^ n) :
    TendstoUniformlyOn F G atTop s := by
  have h0 : Tendsto (fun n : ℕ => 2 * b * 2⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 * b)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h0 (Iio_mem_nhds hε)] with n hn z hz
  rw [dist_comm]
  exact lt_of_le_of_lt (hFG z hz n) hn

theorem exists_limit_contDiffOn_one_closedBall_of_geometric_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ → ℂ → E)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closedBall 0 1)) (b : ℝ)
    (hb : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f (n + 1) z - f n z‖ ≤ b * 2⁻¹ ^ n ∧
      ‖fderivWithin ℝ (f (n + 1)) (closedBall 0 1) z - fderivWithin ℝ (f n) (closedBall 0 1) z‖ ≤
        b * 2⁻¹ ^ n) :
    ∃ g : ℂ → E, ContDiffOn ℝ 1 g (closedBall 0 1) ∧
      TendstoUniformlyOn f g atTop (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closedBall 0 1))
        (fderivWithin ℝ g (closedBall 0 1)) atTop (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z - f 0 z‖ ≤ 2 * b ∧
        ‖fderivWithin ℝ g (closedBall 0 1) z - fderivWithin ℝ (f 0) (closedBall 0 1) z‖ ≤ 2 * b := by
  set D : Set ℂ := closedBall 0 1 with hDdef
  have hD : Convex ℝ D := convex_closedBall 0 1
  have hU : UniqueDiffOn ℝ D := by
    refine uniqueDiffOn_convex hD ?_
    rw [hDdef, interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  set f' : ℕ → ℂ → ℂ →L[ℝ] E := fun n => fderivWithin ℝ (f n) D with hf'def
  set g : ℂ → E := fun z => limUnder atTop (fun n => f n z) with hgdef
  set L : ℂ → ℂ →L[ℝ] E := fun z => limUnder atTop (fun n => f' n z) with hLdef
  have hG : ∀ z ∈ D, Tendsto (fun n => f n z) atTop (𝓝 (g z)) ∧
      ∀ n, dist (f n z) (g z) ≤ 2 * b * 2⁻¹ ^ n := fun z hz =>
    lim_geom_aux (fun n => f n z) b (fun n => by
      rw [dist_comm, dist_eq_norm]; exact (hb n z hz).1)
  have hLz : ∀ z ∈ D, Tendsto (fun n => f' n z) atTop (𝓝 (L z)) ∧
      ∀ n, dist (f' n z) (L z) ≤ 2 * b * 2⁻¹ ^ n := fun z hz =>
    lim_geom_aux (fun n => f' n z) b (fun n => by
      rw [dist_comm, dist_eq_norm]; exact (hb n z hz).2)
  have hfu : TendstoUniformlyOn f g atTop D := tendstoUniformlyOn_of_dist_le_geom_aux D b f g (fun z hz => (hG z hz).2)
  have hLu : TendstoUniformlyOn f' L atTop D := tendstoUniformlyOn_of_dist_le_geom_aux D b f' L (fun z hz => (hLz z hz).2)
  have hLc : ContinuousOn L D :=
    hLu.continuousOn (Frequently.of_forall fun n => (hf n).continuousOn_fderivWithin hU le_rfl)
  have hdiff : ∀ n, DifferentiableOn ℝ (f n) D := fun n => (hf n).differentiableOn one_ne_zero
  have hder : ∀ x ∈ D, HasFDerivWithinAt g (L x) D x := fun x hx =>
    hasFDerivWithinAt_of_tendstoUniformlyOn_fderivWithin_of_convex hD f g L hdiff hLu hLc
      (fun z hz => (hG z hz).1) hx
  have heq : EqOn (fderivWithin ℝ g D) L D := fun x hx => (hder x hx).fderivWithin (hU x hx)
  refine ⟨g, ?_, hfu, hLu.congr_right heq.symm, fun z hz => ⟨?_, ?_⟩⟩
  · show ContDiffOn ℝ (0 + 1) g D
    refine (contDiffOn_succ_iff_fderivWithin hU).2
      ⟨fun x hx => (hder x hx).differentiableWithinAt, fun h => by simp at h, ?_⟩
    exact contDiffOn_zero.2 (hLc.congr heq)
  · have := (hG z hz).2 0
    rw [dist_eq_norm, norm_sub_rev] at this
    simpa using this
  · have := (hLz z hz).2 0
    rw [dist_eq_norm, norm_sub_rev] at this
    rw [heq hz]
    simpa using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ → ℂ → E)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closedBall 0 1)) (b : ℝ)
    (hb : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f (n + 1) z - f n z‖ ≤ b * 2⁻¹ ^ n ∧
      ‖fderivWithin ℝ (f (n + 1)) (closedBall 0 1) z - fderivWithin ℝ (f n) (closedBall 0 1) z‖ ≤
        b * 2⁻¹ ^ n) :
    ∃ g : ℂ → E, ContDiffOn ℝ 1 g (closedBall 0 1) ∧
      TendstoUniformlyOn f g atTop (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closedBall 0 1))
        (fderivWithin ℝ g (closedBall 0 1)) atTop (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z - f 0 z‖ ≤ 2 * b ∧
        ‖fderivWithin ℝ g (closedBall 0 1) z - fderivWithin ℝ (f 0) (closedBall 0 1) z‖ ≤ 2 * b :=
  exists_limit_contDiffOn_one_closedBall_of_geometric_aux f hf b hb
