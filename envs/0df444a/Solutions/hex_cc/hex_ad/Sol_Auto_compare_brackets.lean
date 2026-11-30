-- Prove2me | solution 1 for Auto.compare_brackets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:17:36.230159+00:00
-- url     : https://prove2.me/submissions/333aab7b-a921-40f5-b8c8-311c38a95b26

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_1d.hex_63.Thm_Auto_aux_compareBracketsReal_base

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℝ) {lam mu s x y : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hlam : 0 < lam) (hlammu : lam ≤ mu)
    (hmuone : 1 ≤ mu) (hxy : lam * |y| ≤ mu * |x|) :
    Real.rpow mu (-N) * scaledBracketBumpReal N s x ≤
      Real.rpow lam (-N) * scaledBracketBumpReal N s y := by
  have hmu : 0 < mu := lt_of_lt_of_le zero_lt_one hmuone
  have hxy' : lam * |s⁻¹ * y| ≤ mu * |s⁻¹ * x| := by
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos hs]
    calc
      lam * (s⁻¹ * |y|) = s⁻¹ * (lam * |y|) := by ring
      _ ≤ s⁻¹ * (mu * |x|) :=
        mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hs.le)
      _ = mu * (s⁻¹ * |x|) := by ring
  have hbase := aux_compareBracketsReal_base N hN hlam hmu hlammu hxy'
  unfold scaledBracketBumpReal
  calc
    Real.rpow mu (-N) * (s⁻¹ * Real.rpow (1 + |s⁻¹ * x|) (-N)) =
        s⁻¹ * (Real.rpow mu (-N) * Real.rpow (1 + |s⁻¹ * x|) (-N)) := by ring
    _ ≤ s⁻¹ * (Real.rpow lam (-N) * Real.rpow (1 + |s⁻¹ * y|) (-N)) :=
      mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hs.le)
    _ = Real.rpow lam (-N) * (s⁻¹ * Real.rpow (1 + |s⁻¹ * y|) (-N)) := by ring
end Auto
