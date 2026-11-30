-- Prove2me | solution 1 for Auto.aux_mToK_abs_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:24:45.111289+00:00
-- url     : https://prove2.me/submissions/7c00fd36-91ea-444b-958d-ab2bf61ea1cd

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
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (M : MKernel k)
    (z : RealVector k × ℝ) :
    0 ≤ mToK k hk (fun y => |M y|) z := by
  unfold mToK
  apply integral_nonneg
  intro p
  exact abs_nonneg _
end Auto
