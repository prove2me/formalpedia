-- Prove2me | solution 1 for AesGcmPlain.cnt_pred_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:04:47.526868+00:00
-- url     : https://prove2.me/submissions/1c96486d-a3e0-484c-9c23-b7ae79724158

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000

section
-- module Solutions.AesGcmDebianAllPlainD.PCtrW
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The plain kernels' counter registers, in the generated terms' shape

The generated segment terms build counter block `j` as
`(zw h ||| (revW c <<< 32)) ++ (l.zeroExtend 128).truncate 64`, where `h = read64 (iv + 8)`,
`l = read64 iv` and `c` is `revW (h >>> 32)` advanced by `addW · 0x001#12` (`subW` in the tail).
`cnt h j` is that counter word after `j` increments; `blk_ctrW` identifies the block with
`ctrW (h ++ l) j` (`PMath`), and `wb_word` gives the word stored by `str w9, [x16, #12]`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmKdec (bswap32)

theorem subW_one (x : BitVec 64) : subW x 0x001#12 = (x.truncate 32 - 1#32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [subW, zw, Arm64.AddWithCarry32, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  omega

theorem cnt_pred_pd_oai (h : BitVec 64) (j : Nat) : subW (cnt h (j + 1)) 0x001#12 = cnt h j := by
  rw [subW_one, cnt, cnt]
  congr 1
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end AesGcmPlain
end

theorem solution : type_of% @AesGcmPlain.cnt_pred_pd_oai := @AesGcmPlain.cnt_pred_pd_oai
