-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2CoordinatesGrouped_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:12.824152+00:00
-- url     : https://prove2.me/submissions/04d89d23-35fc-43bf-9f51-a3424e17c53b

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
theorem _root_.solution (k d : ℕ)
    (y0 y1 : RealVector k) (r0 r1 t : ℝ) (x : RealVector (d + 1)) :
    aux_singlyCancellativeA2CoordinatesGrouped k d ((((y0, r0), (y1, r1)), x), t) =
      (((Fin.lastCases r0 y0, Fin.lastCases r1 y1), r0 - t), x) := rfl
end Auto
