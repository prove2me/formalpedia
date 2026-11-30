-- Prove2me | solution 1 for ULHC.D_flip_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:06:20.098576+00:00
-- url     : https://prove2.me/submissions/8f98edbe-443e-4c98-96e4-cec86b1c8152

import Definitions.hex_df.hex_9a.Def_ULHC_Arcs
import Definitions.hex_6d.hex_d4.Def_ULHC_D
import Theorems.hex_f4.hex_7f.Thm_ULHC_D_flip_formula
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
theorem _root_.solution {F H : Finset Edge} {c : Pt} (h : Source F c) (x : Pt) :
    D (flip F c) H x = D F H x + (if x = c then 2 else 0) := by
  have hl := h .l
  have hr := h .r
  simp only [outArc, Bool.not_eq_true'] at hl hr
  have := D_flip_formula F H c x
  rw [hl, hr] at this
  obtain ⟨x1, x2⟩ := x
  obtain ⟨c1, c2⟩ := c
  simp only [Prod.mk.injEq, ite_true, Bool.false_eq_true, ite_false] at this ⊢
  split_ifs at this ⊢ <;> omega
end ULHC
