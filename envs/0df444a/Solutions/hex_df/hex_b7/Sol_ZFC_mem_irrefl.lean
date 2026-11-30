-- Prove2me | solution 1 for ZFC.mem_irrefl
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:58:32.197629+00:00
-- url     : https://prove2.me/submissions/ec0609e6-7b9a-427f-a910-fd6ee2c67d59

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_67.hex_81.Def_ZFC_core


universe u
namespace ZFC

theorem _root_.solution (x : ZFC) : x ∉ x := by
  first | exact _root_.ZFSet.mem_irrefl | (apply _root_.ZFSet.mem_irrefl <;> assumption)


end ZFC
