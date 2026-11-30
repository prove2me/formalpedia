-- Prove2me | solution 1 for Auto.aux_coordinateSum_oldPrismTail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:54:02.639147+00:00
-- url     : https://prove2.me/submissions/e90723e1-15f0-430b-817f-d80432bcbc02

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
theorem _root_.solution (k d : ℕ) (x : RealVector (d + 1)) :
    coordinateSum (aux_oldPrismTail k d x) = coordinateSum x := by
  unfold coordinateSum aux_oldPrismTail
  let e : Fin (d + 1) ≃ Fin (k + 1 + d - k) := finCongr (by omega)
  have hcast : (fun i : Fin (k + 1 + d - k) =>
      x (Fin.cast (by omega) i)) = fun i => x (e.symm i) := by
    funext i
    congr 1
  rw [hcast]
  exact e.symm.sum_comp x
end Auto
