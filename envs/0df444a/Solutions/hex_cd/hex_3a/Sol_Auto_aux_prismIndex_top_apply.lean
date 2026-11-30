-- Prove2me | solution 1 for Auto.aux_prismIndex_top_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:30.895863+00:00
-- url     : https://prove2.me/submissions/e1a351a4-2ac4-41a0-9517-a34aed06b4ac

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1f.hex_fa.Thm_Auto_aux_prismIndex_top

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - n + 1)) :
    prismIndex (n := n) (k := n) hn le_rfl i = aux_topIndex n hn := by
  have hi : i = aux_topFiberIndex n := Fin.ext (by omega)
  rw [hi]
  exact aux_prismIndex_top n hn
end Auto
