-- Prove2me | solution 1 for Auto.aux_twoBump_constant_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:48.798125+00:00
-- url     : https://prove2.me/submissions/4f838ce5-45b4-488f-8c3c-616e8532573a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℝ) (hn : 1 < n) :
    (2 : ℝ) ^ (n - 1) * (4 / (n - 1)) ≤
      2 ^ (1 + n) * (1 + (n - 1)⁻¹) := by
  rw [div_eq_mul_inv]
  have htwo : (2 : ℝ) ^ (n - 1) * 4 = 2 ^ (1 + n) := by
    have hfour : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [hfour, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [← mul_assoc, htwo]
  have hp : 0 ≤ (2 : ℝ) ^ (1 + n) := Real.rpow_nonneg (by norm_num) _
  have hi : 0 ≤ (n - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith
end Auto
