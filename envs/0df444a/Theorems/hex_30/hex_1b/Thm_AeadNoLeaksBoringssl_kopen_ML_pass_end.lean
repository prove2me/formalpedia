-- Prove2me | Theorems.hex_30.hex_1b.Thm_AeadNoLeaksBoringssl_kopen_ML_pass_end
-- name    : AeadNoLeaksBoringssl.kopen_ML_pass_end
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:30.581962+00:00
-- url     : https://prove2.me/theorems/301bbf39-f00b-5fb9-94a8-c4aac3943d83
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the end of a pass of the main loop
-- statement:
--   The last part of a pass of the main loop: the run reaches the return, by the next pass or the tail.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_ML_pass_end (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k H : Nat} (hk : k % 320 = 0)
--       (hge : 192 ≤ c.n - k) (hkn : k ≤ c.n) (hH : H = min ((c.n - k) / 16) 20)
--       (ih : ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
--       (s : State) (hx : XInv c k H s) : Reach c.cpu c.p s c.Q
--   ```
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_open

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open AeadNoLeaksK10O AeadNoLeaksK10O.ML
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kopen_ML_pass_end (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k H : Nat} (hk : k % 320 = 0)
    (hge : 192 ≤ c.n - k) (hkn : k ≤ c.n) (hH : H = min ((c.n - k) / 16) 20)
    (ih : ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
    (s : State) (hx : XInv c k H s) : Reach c.cpu c.p s c.Q := by
  sorry
