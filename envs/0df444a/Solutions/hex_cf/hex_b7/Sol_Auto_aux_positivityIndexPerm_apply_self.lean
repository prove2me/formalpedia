-- Prove2me | solution 1 for Auto.aux_positivityIndexPerm_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:22.468357+00:00
-- url     : https://prove2.me/submissions/a537690d-a3fc-48f4-a7a7-bffb0ceac4fd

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
theorem _root_.solution (k : ℕ) (i : Fin (k + 1)) :
    aux_positivityIndexPerm k i i = Fin.last k := by
  simp [aux_positivityIndexPerm]
end Auto
