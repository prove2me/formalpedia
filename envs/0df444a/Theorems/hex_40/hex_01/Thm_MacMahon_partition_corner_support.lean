-- Prove2me | Theorems.hex_40.hex_01.Thm_MacMahon_partition_corner_support
-- name    : MacMahon.partition_corner_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:50.585163+00:00
-- url     : https://prove2.me/theorems/400172dd-1b09-5549-9d4a-96b4f021a6f6
-- title:
--   Mac Mahon: partition corner support
-- statement:
--   The Mac Mahon construction uses the partition corner support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L23-L24
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L23-L24

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.partition_corner_support : ∀ b : Fin 10, ∀ p : Pair,
    HasCorner p (partitionCorner b) → winner b p = 1 := by sorry
