-- Prove2me | solution 1 for ZFC.subset_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:58:57.39513+00:00
-- url     : https://prove2.me/submissions/c7ad5c09-d447-4a45-bf71-640b3834a8db

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic


universe u

variable {α : Type*} [Small.{u} α]
namespace ZFC

theorem _root_.solution (f : α → ZFC.{u}) (i : α) : f i ⊆ ⋃ i, f i := by
  first | exact _root_.ZFSet.subset_iUnion | (apply _root_.ZFSet.subset_iUnion <;> assumption)


end ZFC
