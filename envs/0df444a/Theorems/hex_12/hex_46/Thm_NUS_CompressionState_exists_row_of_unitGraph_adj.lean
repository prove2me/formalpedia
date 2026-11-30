-- Prove2me | Theorems.hex_12.hex_46.Thm_NUS_CompressionState_exists_row_of_unitGraph_adj
-- name    : NUS.CompressionState.exists_row_of_unitGraph_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:33.819673+00:00
-- url     : https://prove2.me/theorems/12466e7d-d7c0-565a-a318-5dd6419117df
-- title:
--   Compression State: exists row of unit Graph adj
-- statement:
--   The Compression State construction uses the exists row of unit Graph adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2130-L2142
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2130-L2142

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_row_of_unitGraph_adj {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {R : ℤ} {x y : Option V}
    (hxy : (st.unitGraph R).Adj x y) :
    ∃ r : Fin n → ℤ, r ∈ S.colLat P ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R ∧
      st.IsEdgeRow r x y := by sorry
