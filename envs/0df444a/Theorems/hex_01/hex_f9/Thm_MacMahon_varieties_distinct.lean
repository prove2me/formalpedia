-- Prove2me | Theorems.hex_01.hex_f9.Thm_MacMahon_varieties_distinct
-- name    : MacMahon.varieties_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:07:16.175366+00:00
-- url     : https://prove2.me/theorems/01f906b8-7766-5368-81a8-fa61b800d19c
-- title:
--   Mac Mahon: varieties distinct
-- statement:
--   Different Conway labels represent different rotation classes.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L57-L59
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Rotations.lean#L57-L59

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon

theorem MacMahon.varieties_distinct : ∀ i j : Label, i ≠ j → ∀ u v : Label, u ≠ v →
    ∀ r : Fin 24, (∀ f : Fin 6, faceColours i j (rotations r f) = faceColours u v f) →
    i = u ∧ j = v := by sorry
