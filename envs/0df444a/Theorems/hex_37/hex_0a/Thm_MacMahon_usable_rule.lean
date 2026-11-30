-- Prove2me | Theorems.hex_37.hex_0a.Thm_MacMahon_usable_rule
-- name    : MacMahon.usable_rule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:36.964728+00:00
-- url     : https://prove2.me/theorems/370a29a3-b4c3-596f-b065-8e89b0e2002c
-- title:
--   Mac Mahon: usable rule
-- statement:
--   The Mac Mahon construction uses the usable rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L17-L19
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Incidence.lean#L17-L19

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon

theorem MacMahon.usable_rule : ∀ i j : Label, i ≠ j → ∀ p : Pair,
    Usable (i,j) p ↔ p.1 ≠ p.2 ∧
      (p = (i,j) ∨ (p.1 ≠ i ∧ p.2 ≠ j ∧ p ≠ (j,i))) := by sorry
