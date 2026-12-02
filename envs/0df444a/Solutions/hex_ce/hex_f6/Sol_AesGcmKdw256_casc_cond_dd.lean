-- Prove2me | solution 1 for AesGcmKdw256.casc_cond_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:35:57.858839+00:00
-- url     : https://prove2.me/submissions/e4353f91-7486-4102-a4ad-f3eb8e702eea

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
import Definitions.hex_ac.hex_4e.Def_KdwD000
import Theorems.hex_43.hex_fd.Thm_AesGcmKdw256_toInt_rem_dd

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunCc
/-! # The cascade of the dec-256 tail: the common step -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The branch of `Casc c`: `x5 = 16 r` against `16 (7 - c)`. -/
theorem casc_cond_dd_oai {k c : Nat} {s : State} (I : CIn pl ex g m0 k c s) (hc : c ≤ 7) (lit : BitVec 12)
    (hl : (lit.zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 (16 * (7 - c))) :
    ((lit.zeroExtend 64 : BitVec 64).toInt < (s.regs.regs 5#5).toInt) ↔ g.N + c = k + 8 := by
  have := I.hr; have := I.hk
  rw [hl, I.x5, toInt_rem_dd _ (by omega), toInt_rem_dd _ (by omega)]
  omega

end

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.casc_cond_dd_oai := @AesGcmKdw256.casc_cond_dd_oai
