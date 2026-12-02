-- Prove2me | solution 1 for AesGcmAllFw.hi_lo_self_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:48:18.014028+00:00
-- url     : https://prove2.me/submissions/11da95e1-3614-4c0c-8045-933ea0bf512c

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_cb.hex_7b.Def_PlnD000

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Vec
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem hi_lo_self_pd_oai (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

end AesGcmAllFw
end

theorem solution : type_of% @AesGcmAllFw.hi_lo_self_pd_oai := @AesGcmAllFw.hi_lo_self_pd_oai
