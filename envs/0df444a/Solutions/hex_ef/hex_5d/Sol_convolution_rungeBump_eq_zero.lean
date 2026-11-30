-- Prove2me | solution 1 for convolution_rungeBump_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:38.533129+00:00
-- url     : https://prove2.me/submissions/1b51d462-89a7-4101-a5a0-b90774697818

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_00.hex_69.Thm_rungeBump_eq_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {B : Set ℂ} {δ ρ1 : ℝ} (hρ1 : 0 < ρ1) (hρδ : ρ1 ≤ δ)
    {F : ℂ → ℂ} (hFB : ∀ t ∉ B, F t = 0) {z : ℂ} (hz : z ∉ cthickening δ B) :
    (F ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ)) z = 0 := by
  rw [convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply', Pi.zero_apply]
  by_cases ht : t ∈ B
  · have hd : δ < dist z t := by
      by_contra h
      exact hz (mem_cthickening_of_dist_le z t δ B ht (not_lt.1 h))
    rw [rungeBump_eq_zero hρ1 (by rw [← dist_eq_norm]; linarith)]
    simp
  · rw [hFB t ht, zero_mul]
