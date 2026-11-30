-- Prove2me | solution 1 for ULHC.candNCost_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:27:09.275832+00:00
-- url     : https://prove2.me/submissions/d762e61a-2a1b-47b1-b3b8-fa7fe79d6327

import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Theorems.hex_6a.hex_da.Thm_ULHC_allStripsCost_le
import Theorems.hex_c8.hex_ea.Thm_ULHC_APair_flip
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans
import Theorems.hex_6a.hex_01.Thm_ULHC_DWalk_trans
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_a3.hex_4d.Thm_ULHC_card_allStrips
import Theorems.hex_c5.hex_55.Thm_ULHC_card_candN_le
import Theorems.hex_93.hex_84.Thm_ULHC_card_cand_le
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {G : Finset Edge}
namespace ULHC
theorem _root_.solution (G : Finset Edge) : candNCost V G ≤ 300 * (V.card + 1) ^ 3 := by
  have hc := card_cand_le (V := V) G
  have hN := card_candN_le (V := V) G
  have h0 := allStripsCost_le V G
  have hf : (V.filter (IsCell V)).card ≤ V.card := card_filter_le _ _
  have h1 : ∑ u ∈ V.filter (IsCell V),
      (flipCost + allStripsCost V (flip G u) + (allStrips V (flip G u)).card + 1) ≤
      V.card * (9 + 120 * (V.card + 1) ^ 2 + 4 * V.card) := by
    have := Finset.sum_le_card_nsmul (V.filter (IsCell V))
      (fun u => flipCost + allStripsCost V (flip G u) + (allStrips V (flip G u)).card + 1)
      (9 + 120 * (V.card + 1) ^ 2 + 4 * V.card) (fun u _ => by
        have := allStripsCost_le V (flip G u)
        have := card_allStrips (V := V) (F := flip G u)
        unfold flipCost; omega)
    simp only [smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hf)
  unfold candNCost candCost Bd at *
  nlinarith
end ULHC
