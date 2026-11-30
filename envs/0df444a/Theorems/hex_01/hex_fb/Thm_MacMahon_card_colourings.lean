-- Prove2me | Theorems.hex_01.hex_fb.Thm_MacMahon_card_colourings
-- name    : MacMahon.card_colourings
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:44:51.310201+00:00
-- url     : https://prove2.me/theorems/01fbc390-6970-521a-837c-7bdf2c45ad84
-- title:
--   Mac Mahon: card colourings
-- statement:
--   The Mac Mahon construction uses the card colourings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L48-L50
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean#L48-L50

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
set_option autoImplicit true
@[expose] public section
public section
open MacMahon

theorem MacMahon.card_colourings : Fintype.card Colouring = 720 := by sorry
