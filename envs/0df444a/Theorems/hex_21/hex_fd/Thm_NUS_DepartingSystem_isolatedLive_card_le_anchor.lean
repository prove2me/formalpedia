-- Prove2me | Theorems.hex_21.hex_fd.Thm_NUS_DepartingSystem_isolatedLive_card_le_anchor
-- name    : NUS.DepartingSystem.isolatedLive_card_le_anchor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:01.95354+00:00
-- url     : https://prove2.me/theorems/21fd7682-90ce-4445-90c6-055d7e3e3420
-- title:
--   Departing System: isolated Live card le anchor
-- statement:
--   The low-easy/low-type anchor estimate from Section 4: for a nondirect anchor,
--   the isolated vertices consist of the anchor itself, its easy labels, and at most one
--   proper label of each type.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2571-L2636
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2571-L2636

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.isolatedLive_card_le_anchor {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) (hnd : ¬D.IsDirectAnchor i) :
    (st.isolatedLive (8 * M)).card ≤
      1 + (D.easyLabels i).card + (D.properTypes i).card := by sorry
