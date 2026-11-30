-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:19:19.503509+00:00
-- url     : https://prove2.me/submissions/e38778b6-f84c-47e0-88be-232816df78f2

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
theorem _root_.solution (k d : ℕ) :
    (aux_singlyCancellativeA2CoordinatesGroupedEquiv k d :
      aux_singlyCancellativeA2GroupedSource k d → aux_singlyCancellativeA2Target k d) =
      aux_singlyCancellativeA2CoordinatesGrouped k d := by
  funext p
  rcases p with ⟨⟨⟨a0, a1⟩, x⟩, t⟩
  rcases a0 with ⟨y0, r0⟩
  rcases a1 with ⟨y1, r1⟩
  rfl
end Auto
