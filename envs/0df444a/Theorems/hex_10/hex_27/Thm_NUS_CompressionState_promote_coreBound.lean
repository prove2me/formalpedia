-- Prove2me | Theorems.hex_10.hex_27.Thm_NUS_CompressionState_promote_coreBound
-- name    : NUS.CompressionState.promote_coreBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:46.749529+00:00
-- url     : https://prove2.me/theorems/10271d73-c01c-4fea-bb9f-af8d3c748979
-- title:
--   Compression State: promote core Bound
-- statement:
--   Promoting any collection of live representatives raises the core bound by at
--   most one, since an original coordinate belongs to at most one live block.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1036-L1064
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1036-L1064

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.promote_coreBound {p n : ℕ} {S : MinimalNUS p n}
    {P : S.Pairing} {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (st : CompressionState S P C V) (T : Finset V)
    {M : ℤ} (hM : st.CoreBound M) : (st.promote T).CoreBound (M + 1) := by sorry
