-- Prove2me | solution 1 for AesGcmPlain.D192.hl_succ_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:47.171304+00:00
-- url     : https://prove2.me/submissions/314f438d-0c8c-4191-82ee-5f3608b02488

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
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
-- module Solutions.AesGcmDebianAllPlainD.D192.TailAcc
/-! # The GHASH accumulators of the dec-192 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem xorHead_snoc (Y b : BitVec 128) (bs : List (BitVec 128)) :
    xorHead Y (bs ++ [b]) = xorHead Y bs ++ [(if bs = [] then Y else 0) ^^^ b] := by
  cases bs with
  | nil => simp [xorHead]
  | cons d bs => simp [xorHead]

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Tail
/-! # The tail of the dec-192 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
25608, 25672, 25744, 25820): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem hl_succ_pd_oai (g : LG) (k j : Nat) (hkj : k ≤ j) :
    hl g k (j + 1) = hl g k j ++ [(if j = k then g.acc false k else 0) ^^^ cb g j] := by
  unfold hl
  rw [show j + 1 - k = (j - k) + 1 by omega, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, xorHead_snoc, show k + (j - k) = j by omega]
  congr 3
  by_cases h : j = k
  · subst h; simp
  · have h' : j - k ≠ 0 := by omega
    simp [h, h']

end

end AesGcmPlain.D192
end

theorem solution : type_of% @AesGcmPlain.D192.hl_succ_pd_oai := @AesGcmPlain.D192.hl_succ_pd_oai
