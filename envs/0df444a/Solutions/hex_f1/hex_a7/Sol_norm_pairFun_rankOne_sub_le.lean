-- Prove2me | solution 1 for norm_pairFun_rankOne_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:14.752132+00:00
-- url     : https://prove2.me/submissions/4edef3d7-35e1-4c39-89ea-b9943b024b08

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_6c.hex_47.Thm_norm_sum_inner_mul_inner_le
public import Theorems.hex_b6.hex_17.Thm_pairFun_rankOne

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {n : ℕ} {u v : Fin n → L2N} (hu : Orthonormal ℂ u)
    (hv : Orthonormal ℂ v) {ω : Fin n → ℂ} (hω : ∀ i, ‖ω i‖ ≤ 1) (a b : L2N) :
    ‖pairFun u v ω (rankOne a) - pairFun u v ω (rankOne b)‖ ≤ ‖a - b‖ * ‖a‖ + ‖b‖ * ‖a - b‖ := by
  have h : pairFun u v ω (rankOne a) - pairFun u v ω (rankOne b) =
      ∑ i, ω i * (⟪u i, a - b⟫_ℂ * ⟪a, v i⟫_ℂ) + ∑ i, ω i * (⟪u i, b⟫_ℂ * ⟪a - b, v i⟫_ℂ) := by
    rw [pairFun_rankOne, pairFun_rankOne, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_inner_mul_inner_le hu hv ω hω _ _)
    (norm_sum_inner_mul_inner_le hu hv ω hω _ _))
