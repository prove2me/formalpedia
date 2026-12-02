-- Prove2me | solution 1 for Besicovitch.fourChildren_row_column_or_matching
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:15.300561+00:00
-- url     : https://prove2.me/submissions/580052ec-7a32-48f0-bbed-ebabefb7c9c1

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
public import Theorems.hex_4b.hex_3e.Thm_Besicovitch_fourChildren_routing

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    {c L M B11 B12 B21 B22 : ℝ} (hc_one : 1 < c) (hc_two : c ≤ 2)
    (hcL : c ≤ L) (hcM : c ≤ M) (hL : L ≤ 2) (hM : M ≤ 2)
    (hsame_gap : 0 < c * (c + 2) - 4) (hsingle_gap : 1 < 2 * c * (c - 1))
    (hB11 : B11 ≤ 3) (hB12 : B12 ≤ 3) (hB21 : B21 ≤ 3) (hB22 : B22 ≤ 3)
    (hfail : ∀ x y : ℝ, L - 1 ≤ x → x ≤ 1 → M - 1 ≤ y → y ≤ 1 →
      c * (L + M) < fourChildrenSplitDiameter L M x y B11 B12 B21 B22) :
    2 + 2 * (c - 1) * L + (2 * c - 1) * M ≤ B11 + B12 ∨
      2 + 2 * (c - 1) * L + (2 * c - 1) * M ≤ B21 + B22 ∨
      2 + (2 * c - 1) * L + 2 * (c - 1) * M ≤ B11 + B21 ∨
      2 + (2 * c - 1) * L + 2 * (c - 1) * M ≤ B12 + B22 ∨
      (2 * c - 1) * (L + M) ≤ B11 + B22 ∨
      (2 * c - 1) * (L + M) ≤ B12 + B21 := by
  have hc_nonneg : 0 ≤ c := by linarith
  have hc_sub_two : c - 2 ≤ 0 := sub_nonpos.mpr hc_two
  have hcM_mul : c * c ≤ c * M := mul_le_mul_of_nonneg_left hcM hc_nonneg
  have hcL_mul : c * c ≤ c * L := mul_le_mul_of_nonneg_left hcL hc_nonneg
  have hLpart : (c - 2) * 2 ≤ (c - 2) * L := mul_le_mul_of_nonpos_left hL hc_sub_two
  have hMpart : (c - 2) * 2 ≤ (c - 2) * M := mul_le_mul_of_nonpos_left hM hc_sub_two
  have hsameL : 2 * L < c * (L + M) := by nlinarith
  have hsameM : 2 * M < c * (L + M) := by nlinarith
  have hQ : 2 * c ≤ L + M := by linarith
  have hc_sub_one : 0 ≤ c - 1 := sub_nonneg.mpr hc_one.le
  have hQmul : (c - 1) * (2 * c) ≤ (c - 1) * (L + M) :=
    mul_le_mul_of_nonneg_left hQ hc_sub_one
  have hsingle : 1 < (c - 1) * (L + M) := by nlinarith
  have hs11 : L + M + B11 - 2 < c * (L + M) := by nlinarith
  have hs12 : L + M + B12 - 2 < c * (L + M) := by nlinarith
  have hs21 : L + M + B21 - 2 < c * (L + M) := by nlinarith
  have hs22 : L + M + B22 - 2 < c * (L + M) := by nlinarith
  rcases fourChildren_routing hL hM hsameL.le hsameM.le hfail with
    h11 | h12 | h21 | h22 | hrow1 | hrow2 | hcolumn1 | hcolumn2 | hmatching1 | hmatching2
  · linarith
  · linarith
  · linarith
  · linarith
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by nlinarith))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by nlinarith)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith)))))
end Besicovitch
