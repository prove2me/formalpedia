-- Prove2me | solution 1 for ULHC.T.biUnionT_time_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:45:04.56862+00:00
-- url     : https://prove2.me/submissions/75f887e6-bf02-46e5-ac00-be26f4f726aa

import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
import Theorems.hex_0e.hex_27.Thm_ULHC_T_ret_pure
import Theorems.hex_b9.hex_2c.Thm_ULHC_T_time_pure
import Theorems.hex_6e.hex_14.Thm_ULHC_T_ret_bind
import Theorems.hex_e5.hex_b4.Thm_ULHC_T_time_bind
import Theorems.hex_02.hex_a9.Thm_ULHC_T_ret_tick
import Theorems.hex_6c.hex_8d.Thm_ULHC_T_time_tick
import Theorems.hex_8b.hex_9c.Thm_ULHC_T_fsum_le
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


attribute [local simp] ULHC.T.ret_pure
attribute [local simp] ULHC.T.time_pure
attribute [local simp] ULHC.T.ret_bind
attribute [local simp] ULHC.T.time_bind
attribute [local simp] ULHC.T.ret_tick
attribute [local simp] ULHC.T.time_tick

set_option autoImplicit true
open ULHC ULHC.T
open Finset
variable {α β : Type}
namespace ULHC.T
theorem _root_.solution [DecidableEq β] (f : α → TimeM (Finset β)) (s : Finset α) (c d : ℕ)
    (h : ∀ x ∈ s, (f x).time ≤ c) (hd : ∀ x ∈ s, (f x).ret.card ≤ d) :
    (biUnionT f s).time ≤ s.card * (c + d + 1) :=
  fsum_le s _ _ (fun x hx => by have := h x hx; have := hd x hx; dsimp only; omega)
end ULHC.T
