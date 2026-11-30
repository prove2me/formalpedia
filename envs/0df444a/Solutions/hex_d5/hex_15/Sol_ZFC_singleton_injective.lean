-- Prove2me | solution 1 for ZFC.singleton_injective
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:53:11.775901+00:00
-- url     : https://prove2.me/submissions/2e6aeed7-09f0-4e36-81ad-1ffadb50c90a

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution : Function.Injective (@singleton ZFC ZFC _) := by
  exact _root_.ZFSet.singleton_injective


end ZFC
