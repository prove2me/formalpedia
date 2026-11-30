-- Prove2me | Theorems.hex_26.hex_46.Thm_NUS_LiveBlocks_heavy_card_mul_le_removed
-- name    : NUS.LiveBlocks.heavy_card_mul_le_removed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:05.890283+00:00
-- url     : https://prove2.me/theorems/2646d940-aeee-4f5d-b11b-756bff449dd2
-- title:
--   Live Blocks: heavy card mul le removed
-- statement:
--   The Live Blocks construction uses the heavy card mul le removed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L827-L837
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L827-L837

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.LiveBlocks.heavy_card_mul_le_removed {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (L : ℕ) :
    L * (B.heavy L).card ≤ ∑ v ∈ B.heavy L, (B.block v).card := by sorry
