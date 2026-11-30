-- Prove2me | solution 1 for Auto.aux_aToLambda.coordinate_concat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:25:15.941135+00:00
-- url     : https://prove2.me/submissions/e4e15669-1a5a-4ef6-9c7b-4cd86784ea97

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_0d.hex_ec.Thm_Auto_aux_aToLambda_coordinatePerm_concat
public import Theorems.hex_a8.hex_79.Thm_Auto_aux_aToLambda_insertNth_eraseVector_apply_ne
public import Theorems.hex_ff.hex_a8.Thm_Auto_aux_coordinateSum_eraseVector
public import Theorems.hex_7a.hex_fe.Thm_Auto_aux_coordinateSum_insertNth


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) (i : Fin (d + 1))
    (r : ℝ) (x : RealVector (d + 1)) :
    coordinate d i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x)) =
      fun q => if q = i then r + coordinateSum x - x i else -x q := by
  rw [coordinate]
  change rawShear i
    (coordinatePerm d i
      (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r) (eraseVector i x))) = _
  rw [coordinatePerm_concat]
  funext q
  by_cases hqi : q = i
  · subst q
    simp only [rawShear, ite_true]
    change coordinateSum (i.insertNth r (eraseVector i x) : RealVector (d + 1)) =
      r + coordinateSum x - x i
    rw [aux_coordinateSum_insertNth]
    rw [aux_coordinateSum_eraseVector d i x]
    ring
  · simp only [rawShear, if_neg hqi]
    congr 1
    exact insertNth_eraseVector_apply_ne d i q r x hqi
end Auto.aux_aToLambda
