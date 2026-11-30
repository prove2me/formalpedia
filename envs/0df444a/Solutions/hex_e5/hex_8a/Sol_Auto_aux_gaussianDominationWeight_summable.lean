-- Prove2me | solution 1 for Auto.aux_gaussianDominationWeight_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:54:46.963246+00:00
-- url     : https://prove2.me/submissions/ed9793f4-f1f7-45aa-a938-b8b0f0988986

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    Summable aux_gaussianDominationWeight := by
  let r : ℝ := Real.rpow 2 (-(1 / 2 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrlt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr : |r| < 1 := by simpa [abs_of_pos hrpos] using hrlt
  have hgeom : Summable (fun a : ℕ => r ^ a) :=
    summable_geometric_of_abs_lt_one hr
  have hterm (a : ℕ) : r ^ a = Real.rpow 2 (-((a : ℝ) / 2)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hprod := aux_summable_finTwo_product
    (fun a => (pow_nonneg hrpos.le a)) (fun a => (pow_nonneg hrpos.le a)) hgeom hgeom
  convert hprod using 1
  funext m
  unfold aux_gaussianDominationWeight aux_natPairWeight
  rw [hterm (m 0), hterm (m 1)]
  calc
    Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 2) =
        Real.rpow 2 (-(((m 0 : ℕ) : ℝ) / 2) +
          -(((m 1 : ℕ) : ℝ) / 2)) := by
      congr 1
      push_cast
      ring
    _ = _ := Real.rpow_add (by norm_num) _ _
end Auto
