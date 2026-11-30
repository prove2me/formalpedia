-- Prove2me | solution 1 for Auto.aux_orthogonalDomination_algebra
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:21:31.050375+00:00
-- url     : https://prove2.me/submissions/85cba7bc-3b07-4a7d-a136-49eb6a2687fc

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
theorem _root_.solution (s c A B P Q : ℝ)
    (hs : 0 < s) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hsq : s ^ 2 + c ^ 2 = 1)
    (hfirst : P * s ≤ B + A * c)
    (hsecond : Q ≤ s * A + c * P) :
    P ≤ 2 * s⁻¹ * B ∨ Q ≤ 2 * s⁻¹ * A := by
  by_cases hleft : P ≤ 2 * s⁻¹ * B
  · exact Or.inl hleft
  · right
    have hlt : 2 * s⁻¹ * B < P := lt_of_not_ge hleft
    have hmul : 2 * B < s * P := by
      calc
        2 * B = s * (2 * s⁻¹ * B) := by
          field_simp [ne_of_gt hs]
        _ < s * P := mul_lt_mul_of_pos_left hlt hs
    have hBlt : B < c * A := by
      nlinarith [hfirst, hmul]
    have hsp : s * P < 2 * c * A := by
      nlinarith [hfirst, hBlt]
    have hspc : c * (s * P) ≤ 2 * c ^ 2 * A := by
      calc
        c * (s * P) ≤ c * (2 * c * A) :=
          mul_le_mul_of_nonneg_left (le_of_lt hsp) hc
        _ = 2 * c ^ 2 * A := by ring
    have hcSq : c ^ 2 ≤ 1 := by
      nlinarith [hsq, sq_nonneg s]
    have hcA : c ^ 2 * A ≤ A := by
      calc
        c ^ 2 * A ≤ 1 * A := mul_le_mul_of_nonneg_right hcSq hA
        _ = A := one_mul A
    have hmain : s * Q ≤ 2 * A := by
      calc
        s * Q ≤ s * (s * A + c * P) :=
          mul_le_mul_of_nonneg_left hsecond hs.le
        _ = s ^ 2 * A + c * (s * P) := by ring
        _ ≤ s ^ 2 * A + 2 * c ^ 2 * A := by gcongr
        _ = (s ^ 2 + c ^ 2) * A + c ^ 2 * A := by ring
        _ = A + c ^ 2 * A := by rw [hsq]; ring
        _ ≤ 2 * A := by linarith
    calc
      Q = s⁻¹ * (s * Q) := by
        field_simp [ne_of_gt hs]
      _ ≤ s⁻¹ * (2 * A) :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hs.le)
      _ = 2 * s⁻¹ * A := by ring
end Auto
