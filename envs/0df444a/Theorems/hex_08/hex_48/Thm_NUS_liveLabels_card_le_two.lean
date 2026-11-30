-- Prove2me | Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
-- name    : NUS.liveLabels_card_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:17:33.055405+00:00
-- url     : https://prove2.me/theorems/0848adee-d196-522d-bbd8-212db4f9986d
-- title:
--   NUS: live Labels card le two
-- statement:
--   The NUS construction uses the live Labels card le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L503-L508
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L503-L508

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.liveLabels_card_le_two {n : ℕ} {V : Type*} (B : LiveBlocks n V)
    (t : Sym2 (Fin n)) : (liveLabels B t).card ≤ 2 := by sorry
