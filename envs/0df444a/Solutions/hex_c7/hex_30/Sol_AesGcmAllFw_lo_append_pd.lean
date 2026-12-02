-- Prove2me | solution 1 for AesGcmAllFw.lo_append_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:48:18.990154+00:00
-- url     : https://prove2.me/submissions/33757afc-324a-4562-acef-df0a7fdbf0ca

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

theorem lo_append_pd_oai (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

end AesGcmAllFw
end

theorem solution : type_of% @AesGcmAllFw.lo_append_pd_oai := @AesGcmAllFw.lo_append_pd_oai
