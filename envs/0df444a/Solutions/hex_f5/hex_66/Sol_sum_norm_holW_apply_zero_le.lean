-- Prove2me | solution 1 for sum_norm_holW_apply_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:33.925239+00:00
-- url     : https://prove2.me/submissions/3797b087-2a8c-4d00-b6db-53e89d0f286e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_92.Thm_apply_zero_eq_inner
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) {n : ℕ} {v : Fin n → L2N}
    (hv : Orthonormal ℂ v) : ∑ i, ‖holW G k r θ (v i) 0‖ ^ 2 ≤ 1 := by
  have hu := holW_mem_unitary k isOpen_ball hG (circ_mem_ball hr) hθ
  have he : ‖star (holW G k r θ) e0‖ = 1 := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hu)]
    simp [e0, lp.norm_single]
  have := hv.sum_inner_products_le (star (holW G k r θ) e0) (s := Finset.univ)
  rw [he, one_pow] at this
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_zero_eq_inner, norm_inner_symm]
