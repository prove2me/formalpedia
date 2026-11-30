-- Prove2me | Theorems.hex_10.hex_66.Thm_NUS_DepartingSystem_row_core_norm_le
-- name    : NUS.DepartingSystem.row_core_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:44.934302+00:00
-- url     : https://prove2.me/theorems/106625dd-0838-4c2c-be76-5abb86b56470
-- title:
--   Departing System: row core norm le
-- statement:
--   The Departing System construction uses the row core norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1758-L1762
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1758-L1762

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.DepartingSystem.row_core_norm_le (st : CompressionState S P C V) {M : ℤ}
    (hM : st.CoreBound M) (D : DepartingSystem P st.blocks) (e : OrderedDistinct V) :
    ∑ c : C, |st.basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inl c)| ≤
      4 * M := by sorry
