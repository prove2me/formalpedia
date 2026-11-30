-- Prove2me | solution 1 for ULHC.connB_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:56:01.300027+00:00
-- url     : https://prove2.me/submissions/1b12204e-34fa-45ea-8a9e-0939a415dfb0

import Definitions.hex_0d.hex_75.Def_ULHC_CrPath
import Definitions.hex_96.hex_fd.Def_ULHC_Comp
import Definitions.hex_ef.hex_96.Def_ULHC_Phase2
import Definitions.hex_b7.hex_d1.Def_ULHC_Enum
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_3f.hex_91.Thm_ULHC_ccls_eq
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F G : Finset Edge}
namespace ULHC
theorem _root_.solution (hFV : Inside V F) {x y : Pt} (hx : x ∈ V) (hy : y ∈ V) :
    connB V F x y = true ↔ Conn F x y := by
  simp only [connB, decide_eq_true_eq, ccls_eq hFV hx, cls, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
end ULHC
