-- Prove2me | Theorems.hex_00.hex_a6.Thm_NUS_DepartingSystem_row_sub_live_eq
-- name    : NUS.DepartingSystem.row_sub_live_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:58.887393+00:00
-- url     : https://prove2.me/theorems/00a6cbed-3530-4142-b35c-7ed9b964ba08
-- title:
--   Departing System: row sub live eq
-- statement:
--   Same-type proper rows differ by exactly the unit vector between their labels.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1770-L1788
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1770-L1788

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

theorem NUS.DepartingSystem.row_sub_live_eq (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e e' : OrderedDistinct V)
    (hanchor : e.1.1 = e'.1.1) (htype : D.liveType e = D.liveType e') :
    (fun v => st.basis.repr
      (Submodule.Quotient.mk (D.row e - D.row e')) (Sum.inr v)) =
      Pi.single e.1.2 1 - Pi.single e'.1.2 1 := by sorry
