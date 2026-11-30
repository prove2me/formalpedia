-- Prove2me | solution 1 for Auto.aux_positivityCubePairEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:48.561199+00:00
-- url     : https://prove2.me/submissions/8633647e-a6c0-443f-a55a-0ed8446e7ab0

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
theorem _root_.solution (k : ℕ) (i : Fin (k + 1))
    (y : RealVector (k + 1) × RealVector (k + 1)) :
    aux_positivityCubePairEquiv k i y =
      (aux_positivityCoordinatePerm k i y.1, aux_positivityCoordinatePerm k i y.2) := by
  rfl
end Auto
