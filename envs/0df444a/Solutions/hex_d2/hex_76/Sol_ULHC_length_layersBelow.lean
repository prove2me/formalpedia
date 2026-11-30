-- Prove2me | solution 1 for ULHC.length_layersBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:23:15.084511+00:00
-- url     : https://prove2.me/submissions/8039a1b3-974b-493b-b9c7-210d61205552

import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_46.hex_af.Def_ULHC_CostTwoFactor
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
open Finset TF
namespace ULHC
theorem _root_.solution (V : Finset Pt) (F : Finset Edge) :
    ∀ k, (layersBelow V F k).length = k
  | 0 => rfl
  | k + 1 => by simp [layersBelow, solution V F k]
end ULHC
