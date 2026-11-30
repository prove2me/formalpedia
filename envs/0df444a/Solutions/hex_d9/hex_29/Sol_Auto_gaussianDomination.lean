-- Prove2me | solution 1 for Auto.gaussianDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:21.606785+00:00
-- url     : https://prove2.me/submissions/7902477b-0780-4fb2-8ea6-8cadab3e1089

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_23.hex_2f.Thm_Auto_aux_gaussianDomination_gaussianRescale_nonneg
public import Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
public import Theorems.hex_cd.hex_07.Thm_Auto_aux_gaussianDomination_dyadic_selector
public import Theorems.hex_39.hex_0c.Thm_Auto_aux_gaussianDomination_one_term_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N s x : ℝ) (hN : 1 < N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤
      C_gaussianDomination * Real.rpow 2 N *
        ∑' m : ℕ, Real.rpow 2 ((1 - N) * (m : ℝ)) *
          gaussianRescale ((2 : ℝ) ^ m * s) x := by
  let f : ℕ → ℝ := fun m =>
    Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x
  have hsum : Summable f := by
    simpa only [f] using aux_gaussianDomination_weight_summable N s x hN hs
  have hnonneg (m : ℕ) : 0 ≤ f m := by
    dsimp [f]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianDomination_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hs) x)
  obtain ⟨m, hmupper, hmbranch⟩ := aux_gaussianDomination_dyadic_selector |s⁻¹ * x|
  have hterm : scaledBracketBumpReal N s x ≤
      Real.exp Real.pi * Real.rpow 2 N * f m := by
    dsimp [f]
    exact aux_gaussianDomination_one_term_bound N s x hN hs m hmupper hmbranch
  have hle : f m ≤ ∑' j : ℕ, f j :=
    hsum.le_tsum m (fun j _ => hnonneg j)
  have hcoeff : 0 ≤ Real.exp Real.pi * Real.rpow 2 N :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  rw [C_gaussianDomination]
  calc
    scaledBracketBumpReal N s x ≤ Real.exp Real.pi * Real.rpow 2 N * f m := hterm
    _ ≤ Real.exp Real.pi * Real.rpow 2 N * ∑' j : ℕ, f j :=
      mul_le_mul_of_nonneg_left hle hcoeff
    _ = Real.exp Real.pi * Real.rpow 2 N *
        ∑' m : ℕ, Real.rpow 2 ((1 - N) * (m : ℝ)) *
          gaussianRescale ((2 : ℝ) ^ m * s) x := by rfl
end Auto
