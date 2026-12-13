-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedDerivativeTailUniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:14:57.893967+00:00
-- url     : https://prove2.me/submissions/dcd996c8-0a6e-4570-8c3c-5fef4e82ca05

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem solution (W : ℝ → ℝ) (r b y : ℝ) (hr : 0 ≤ r) (hy : 0 ≤ y) (hyb : y ≤ b)
    (hW : Monotone W) (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi 0)) :
    IntegrableOn (fun z => Real.exp (-r*z)*deriv W (z-y)) (Ioi b) ∧
      tailLaplace (fun z => deriv W (z-y)) r b ≤ tailLaplace (deriv W) r 0 := by
  let c := -y+b
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hIc : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi c) :=
    hI.mono_set (Ioi_subset_Ioi hc)
  obtain ⟨hInt,hEq⟩ := Bridges.translateTailLaplace (deriv W) r (-y) b hIc
  have hEq' : tailLaplace (fun z => deriv W (z-y)) r b =
      Real.exp (-r*y)*tailLaplace (deriv W) r c := by
    simpa only [sub_eq_add_neg,add_comm,mul_neg,neg_mul,c] using hEq
  refine ⟨by simpa only [sub_eq_add_neg,add_comm] using hInt,?_⟩
  rw [hEq']
  have hPos : 0 ≤ tailLaplace (deriv W) r c := integral_nonneg (fun _ =>
    mul_nonneg (Real.exp_pos _).le hW.deriv_nonneg)
  have hTail : tailLaplace (deriv W) r c ≤ tailLaplace (deriv W) r 0 :=
    setIntegral_mono_set hI (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le
      hW.deriv_nonneg) (Eventually.of_forall (Ioi_subset_Ioi hc))
  exact (mul_le_of_le_one_left hPos (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hy))).trans hTail
