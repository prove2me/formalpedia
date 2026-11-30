-- Prove2me | solution 1 for ULHC.twoFactor_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:01:25.509816+00:00
-- url     : https://prove2.me/submissions/b1b3b5e1-50cf-46e6-b756-4e80ee1e3e8d

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Theorems.hex_c8.hex_b2.Thm_ULHC_TF_stuck_full
import Theorems.hex_e2.hex_12.Thm_ULHC_TF_augLoop_final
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
open TF
namespace ULHC
theorem _root_.solution {V : Finset Pt} (h : twoFactor V = none) : ¬ ∃ F, Deg2 V F := by
  dsimp only [twoFactor] at h
  split_ifs at h with hall
  rintro ⟨G, hG⟩
  exact hall (stuck_full (augLoop_final V).1 (augLoop_final V).2 hG)
end ULHC
