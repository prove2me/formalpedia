-- Prove2me | solution 1 for ZFC.insert_eq
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:00:38.952314+00:00
-- url     : https://prove2.me/submissions/fde12ecd-7e2c-4e12-8f36-95d145d91d30

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution (x y : ZFC) : insert x y = {x} ∪ y := by
  first | exact _root_.ZFSet.insert_eq | (apply _root_.ZFSet.insert_eq <;> assumption)


end ZFC
