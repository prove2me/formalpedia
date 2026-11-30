-- Prove2me | solution 1 for generator_holU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:53.477244+00:00
-- url     : https://prove2.me/submissions/108a834f-5ed7-4398-a86b-42aaf0b6adad

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_80.hex_88.Thm_hasDerivWithinAt_holH
public import Theorems.hex_d9.hex_ff.Thm_holL_eq
public import Theorems.hex_b7.hex_68.Thm_holR_mem_unitary
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) {r : ℝ} (hr : r ∈ Icc 0 b) (hA : IsSelfAdjoint (holA G k r)) :
    generator (holU G k) b r = holL G k r := by
  have hsub : Icc 0 b ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right hb1
  have hr' := hsub hr
  have hH := (hasDerivWithinAt_holH k hG hr').mono hsub
  have hU : HasDerivWithinAt (holU G k) (star ((-(I * k ^ 2 / 2)) •
      (star (holR G k r) * holV G k r * holA G k r * holR G k r))) (Icc 0 b) r := hH.star
  have hRu := holR_mem_unitary k isOpen_ball hG seg_mem_ball hr'
  have hRR : ∀ X : L2N →L[ℂ] L2N, holR G k r * (star (holR G k r) * X) = X := fun X => by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hRu, one_mul]
  unfold generator
  have hderiv := hU.derivWithin (uniqueDiffOn_Icc hb0 r hr)
  change -I • (star (holU G k r) * derivWithin (holU G k) (Icc 0 b) r) = holL G k r
  rw [hderiv, holL_eq, holU, star_star]
  simp only [holH, star_mul, star_star, star_smul, hA.star_eq, mul_smul_comm,
    smul_smul, mul_assoc, hRR]
  congr 1
  simp only [Complex.star_def, map_neg, map_mul, map_div₀, map_pow,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring_nf
  rw [I_sq]
  ring
