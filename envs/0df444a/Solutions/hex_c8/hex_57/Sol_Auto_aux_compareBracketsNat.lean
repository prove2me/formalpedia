-- Prove2me | solution 1 for Auto.aux_compareBracketsNat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:18:38.691396+00:00
-- url     : https://prove2.me/submissions/9f085852-0680-4aa5-8250-856c07868f89

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a1.hex_f0.Thm_Auto_aux_compareBracketsNat_base

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {lam mu s x y : ℝ}
    (hs : 0 < s) (_hN : 0 < N) (hlam : 0 < lam) (hlammu : lam ≤ mu)
    (hmuone : 1 ≤ mu) (hxy : lam * |y| ≤ mu * |x|) :
    mu⁻¹ ^ N * scaledBracketBump N s x ≤ lam⁻¹ ^ N * scaledBracketBump N s y := by
  have hmu : 0 < mu := lt_of_lt_of_le zero_lt_one hmuone
  have hxy' : lam * |s⁻¹ * y| ≤ mu * |s⁻¹ * x| := by
    rw [abs_mul, abs_mul, abs_inv, abs_of_pos hs]
    calc
      lam * (s⁻¹ * |y|) = s⁻¹ * (lam * |y|) := by ring
      _ ≤ s⁻¹ * (mu * |x|) :=
        mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hs.le)
      _ = mu * (s⁻¹ * |x|) := by ring
  have hbase := aux_compareBracketsNat_base N hlam hmu hlammu hxy'
  unfold scaledBracketBump
  calc
    mu⁻¹ ^ N * (s⁻¹ * bracketBump (s⁻¹ * x) ^ N) =
        s⁻¹ * (mu⁻¹ ^ N * bracketBump (s⁻¹ * x) ^ N) := by ring
    _ ≤ s⁻¹ * (lam⁻¹ ^ N * bracketBump (s⁻¹ * y) ^ N) :=
      mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hs.le)
    _ = lam⁻¹ ^ N * (s⁻¹ * bracketBump (s⁻¹ * y) ^ N) := by ring
end Auto
