-- Prove2me | solution 1 for AesGcmKdw256.casc_cond
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T19:47:13.268237+00:00
-- url     : https://prove2.me/submissions/1dae47fc-7a35-45ce-8868-4c1148208f48

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_8b.hex_2b.Thm_AesGcmKdw256_toInt_rem

section
-- module Solutions.AesGcmDebianKdec.K256.TRunCc
/-! # The cascade of the dec-256 tail: the common step -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The branch of `Casc c`: `x5 = 16 r` against `16 (7 - c)`. -/
theorem casc_cond_oai {k c : Nat} {s : State} (I : CIn pl ex g m0 k c s) (hc : c ≤ 7) (lit : BitVec 12)
    (hl : (lit.zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 (16 * (7 - c))) :
    ((lit.zeroExtend 64 : BitVec 64).toInt < (s.regs.regs 5#5).toInt) ↔ g.N + c = k + 8 := by
  have := I.hr; have := I.hk
  rw [hl, I.x5, toInt_rem _ (by omega), toInt_rem _ (by omega)]
  omega

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.casc_cond_oai := @AesGcmKdw256.casc_cond_oai
