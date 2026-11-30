-- Prove2me | solution 1 for ULHC.side_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:22:40.854327+00:00
-- url     : https://prove2.me/submissions/3c8c67a8-9472-4965-a5d4-74b17b91b7e8

import Definitions.hex_26.hex_91.Def_ULHC_Phase
import Definitions.hex_ef.hex_96.Def_ULHC_Phase2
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
open Finset Classical
namespace ULHC
theorem _root_.solution (s s' : Side) : s' = s ∨ s' = s.opp ∨ s' = latA s ∨ s' = latB s := by
  cases s <;> cases s' <;> simp [Side.opp, latA, latB]
end ULHC
