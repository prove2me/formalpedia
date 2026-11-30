-- Prove2me | solution 1 for ZFC.mem_sUnion_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:53:20.99325+00:00
-- url     : https://prove2.me/submissions/16349620-7951-4184-b0cd-8869e8b9aedb

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_d1.hex_c7.Def_ZFC_ops


universe u
namespace ZFC

theorem _root_.solution {x y z : ZFC} (hy : y ∈ z) (hz : z ∈ x) : y ∈ ⋃₀ x := by
  first | exact _root_.ZFSet.mem_sUnion_of_mem | (apply _root_.ZFSet.mem_sUnion_of_mem <;> assumption)


end ZFC
