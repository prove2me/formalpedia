-- Prove2me | Theorems.hex_31.hex_77.Thm_NUS_ForestPivotPlan_finishRound_mass_add_heavy_le
-- name    : NUS.ForestPivotPlan.finishRound_mass_add_heavy_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:26.917193+00:00
-- url     : https://prove2.me/theorems/3177a815-65c1-569c-b957-3aa4a3165a55
-- title:
--   Forest Pivot Plan: finish Round mass add heavy le
-- statement:
--   The Forest Pivot Plan construction uses the finish Round mass add heavy le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3590-L3604
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3590-L3604

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.finishRound_mass_add_heavy_le (plan : ForestPivotPlan st R) (L : ℕ) :
    (plan.finishRound L).blocks.mass +
        L * (plan.contract.blocks.heavy L).card ≤ st.blocks.mass := by sorry
