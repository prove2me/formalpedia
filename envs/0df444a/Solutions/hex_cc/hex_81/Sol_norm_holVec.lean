-- Prove2me | solution 1 for norm_holVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:23.802635+00:00
-- url     : https://prove2.me/submissions/27468d85-d904-48b2-89d8-7aa6084c6221

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_4f.hex_0f.Thm_norm_unitary_apply
public import Theorems.hex_bc.hex_71.Thm_norm_e0
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_5e.hex_a0.Thm_holM_mem_unitary
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r θ : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hθ : θ ∈ Icc 0 (2 * π)) : ‖holVec G k r θ‖ = 1 := by
  rw [holVec, norm_unitary_apply (holM_mem_unitary k hG hr),
    norm_unitary_apply (Unitary.star_mem
      (holW_mem_unitary k isOpen_ball hG (circ_mem_ball hr) hθ)), norm_e0]
