-- Prove2me | solution 3 for Auto.aux_prismCoordinateReorderEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:23.449454+00:00
-- url     : https://prove2.me/submissions/24414330-a8d7-4da9-83e4-154ae7ad9d26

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
theorem solution (k d : ℕ) (u a : RealVector k)
    (s : ℝ) (t : RealVector d) :
    aux_prismCoordinateReorderEquiv k d (u, (s, (a, t))) = ((a, u), (s, t)) := by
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
  | (try unfold aux_prismCoordinateReorderEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
