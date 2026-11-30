-- Prove2me | solution 1 for eqOn_of_linear_ode_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:30.357196+00:00
-- url     : https://prove2.me/submissions/822e88a9-d0b7-4bbc-859d-bf30a5a3c4c0

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8d.hex_b2.Thm_eqOn_of_ode_Icc
public import Theorems.hex_19.hex_f9.Thm_lipschitzWith_mul_left

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
omit [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} {b : ℝ} (hC : ContinuousOn C (Icc 0 b))
    {W V : ℝ → 𝔸}
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (C t * W t) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (C t * V t) (Icc 0 b) t) (h0 : W 0 = V 0) :
    EqOn W V (Icc 0 b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hC
  exact eqOn_of_ode_Icc (v := fun t x => C t * x) (fun t ht => lipschitzWith_mul_left (hM t ht))
    hW hV h0
