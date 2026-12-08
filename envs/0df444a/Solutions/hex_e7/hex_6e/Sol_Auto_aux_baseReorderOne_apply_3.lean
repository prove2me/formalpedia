-- Prove2me | solution 3 for Auto.aux_baseReorderOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:25:54.33915+00:00
-- url     : https://prove2.me/submissions/df20699e-cfdb-4ca8-b3c6-53d26fffd87c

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
theorem solution (n : ℕ)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
    aux_baseReorderOne n p = (p.2, (p.1.1 0, p.1.2 0)) := by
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
  | (try unfold aux_baseReorderOne; first | rfl | simp_all | ring | omega | grind | aesop)
