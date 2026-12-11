-- Prove2me | Theorems.hex_3d.hex_15.Thm_AeadNoLeaksBoringssl_kseal_I5_loop
-- name    : AeadNoLeaksBoringssl.kseal_I5_loop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:27.115315+00:00
-- url     : https://prove2.me/theorems/3d15f826-aa8d-5d25-90ae-53629a9e84a0
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_seal — the rounds of the five-block set-up
-- statement:
--   The ten double rounds of the five-block set-up: from the loop head at round 0, every continuation reached from the loop exit is reached.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_seal`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KsealCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kseal_I5_loop (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
--       (hal : s1.spAligned = true) (Q : State → Prop)
--       (hx : ∀ s, LInv c s1 0x2d0 10 s → Reach c.cpu c.p s Q) :
--       ∀ s, LInv c s1 0x80 0 s → Reach c.cpu c.p s Q
--   ```
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_seal

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open AeadNoLeaksK9S AeadNoLeaksK9S.I5
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)
open AeadNoLeaksK9S.ML (vlist hrow stB )

theorem AeadNoLeaksBoringssl.kseal_I5_loop (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, LInv c s1 0x2d0 10 s → Reach c.cpu c.p s Q) :
    ∀ s, LInv c s1 0x80 0 s → Reach c.cpu c.p s Q := by
  sorry
