-- Prove2me | solution 1 for Auto.thetaTOffcenter_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:45:43.472519+00:00
-- url     : https://prove2.me/submissions/b5031f76-1726-4ac9-878e-ff76273e1f59

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (R v t : ℝ) (hR : 0 < R) (hv : 3 * R ≤ |v|)
    (ht : t ∈ Set.Icc 1 2) :
    bracketBump (v - t * R) ≤ 3 * bracketBump v := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htR : |t * R| ≤ 2 * R := by
    rw [abs_of_nonneg (mul_nonneg ht0 hR.le)]
    gcongr
    exact ht.2
  have habs : |v| ≤ |v - t * R| + |t * R| := by
    calc
      |v| = |(v - t * R) + t * R| := by congr 1; ring
      _ ≤ |v - t * R| + |t * R| := abs_add_le _ _
  have hshift : |v| ≤ 3 * |v - t * R| := by
    nlinarith
  have htri : 1 + |v| ≤ 3 * (1 + |v - t * R|) := by
    nlinarith [abs_nonneg (v - t * R)]
  rw [bracketBump, bracketBump]
  calc
    (1 + |v - t * R|)⁻¹ = 1 / (1 + |v - t * R|) := by rw [one_div]
    _ ≤ 3 / (1 + |v|) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using htri)
    _ = 3 * (1 + |v|)⁻¹ := by rw [div_eq_mul_inv]
end Auto
