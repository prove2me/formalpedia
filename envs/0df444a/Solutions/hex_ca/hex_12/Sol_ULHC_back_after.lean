-- Prove2me | solution 1 for ULHC.back_after
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:33:35.698189+00:00
-- url     : https://prove2.me/submissions/695e4e13-6e07-457d-8853-3159391e27b0

import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Theorems.hex_a1.hex_b0.Thm_ULHC_mem_after
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_fa.hex_ba.Thm_ULHC_nOn_back
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {F : Finset Edge} {c : Pt} {s : Side} {k : ℕ}
  (hk : k % 2 = 0) (hpat : StripPat F c s (k + 2))
include hk hpat
namespace ULHC
theorem _root_.solution : back c s ∉ flipCol F c s (k + 2) := by
  rw [mem_after, nOn_back c s (by omega)]; simp [hpat.1]
end ULHC
