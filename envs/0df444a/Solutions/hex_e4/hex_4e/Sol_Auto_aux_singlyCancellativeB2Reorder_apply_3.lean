-- Prove2me | solution 3 for Auto.aux_singlyCancellativeB2Reorder_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:27:43.72215+00:00
-- url     : https://prove2.me/submissions/fd273a4b-eed6-4881-8a78-f6adff023eba

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
theorem solution (k d : ℕ)
    (y : RealVector k × RealVector k) (t : ℝ) (x : RealVector d) :
    aux_singlyCancellativeB2Reorder k d (y, (t, x)) = ((y, x), t) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold aux_singlyCancellativeB2Reorder; first | rfl | simp_all | ring | omega | grind | aesop)
