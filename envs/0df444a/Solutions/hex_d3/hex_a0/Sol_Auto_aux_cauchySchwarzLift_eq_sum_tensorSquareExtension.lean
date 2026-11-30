-- Prove2me | solution 1 for Auto.aux_cauchySchwarzLift_eq_sum_tensorSquareExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:08:51.747466+00:00
-- url     : https://prove2.me/submissions/fc51b6e4-13d0-494f-910f-f19b5aba7fe3

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ) :
    cauchySchwarzLift rho phi = fun y => ∑ j,
      tensorSquareExtension (k + 1) (by omega) (Fin.last k)
        (fun x => |rho j x|) (phi j) y := by
  have herase (x : RealVector (k + 1)) :
      aux_eraseVector (k + 1) (by omega) (Fin.last k) x =
        fun i => x i.castSucc := by
    funext i
    simp [aux_eraseVector]
  funext y
  unfold cauchySchwarzLift tensorSquareExtension
  simp only [herase]
  rfl
end Auto
