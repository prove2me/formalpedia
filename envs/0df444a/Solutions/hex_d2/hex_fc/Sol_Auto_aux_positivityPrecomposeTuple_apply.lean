-- Prove2me | solution 1 for Auto.aux_positivityPrecomposeTuple_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:20:41.91098+00:00
-- url     : https://prove2.me/submissions/f0b3a9fe-1a06-420c-848b-3195ba70b0af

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
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (a : Fin n) (z : RealVector n) :
    aux_positivityPrecomposeTuple n k hkn i F a z =
      F a ((aux_positivityFullCoordinatePerm n k hkn i).symm z) := by
  rfl
end Auto
