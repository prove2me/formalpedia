-- Prove2me | Theorems.hex_2c.hex_3a.Thm_NUS_liveLabels_source_pair
-- name    : NUS.liveLabels_source_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:38.333243+00:00
-- url     : https://prove2.me/theorems/2c3a2c14-8ef3-452a-85ba-563c41e47e86
-- title:
--   NUS: live Labels source pair
-- statement:
--   The NUS construction uses the live Labels source pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L510-L516
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L510-L516

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.liveLabels_source_pair {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} {t : Sym2 (Fin n)}
    (ht : t ∈ MinimalNUS.rectangle (B.block i) (B.block j)) :
    liveLabels B t = {i, j} := by sorry
