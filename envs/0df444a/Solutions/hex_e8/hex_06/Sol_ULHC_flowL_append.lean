-- Prove2me | solution 1 for ULHC.flowL_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:15:59.238434+00:00
-- url     : https://prove2.me/submissions/2b5df3d6-655a-4ad6-a6f9-107787a7fd04

import Definitions.hex_35.hex_10.Def_ULHC_Conn
import Definitions.hex_63.hex_c5.Def_ULHC_Planar
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (u : Pt) (l₁ l₂ : List Pt) (e : Edge) :
    flowL u (l₁ ++ l₂) e = flowL u l₁ e + flowL ((u :: l₁).getLast (by simp)) l₂ e := by
  induction l₁ generalizing u with
  | nil => simp [flowL]
  | cons v l ih =>
    simp only [List.cons_append, flowL, ih v, List.getLast_cons_cons]
    ring
end ULHC
