-- Prove2me | Theorems.hex_40.hex_4c.Thm_ChachaPoly2Kopen_O128_loop_kop2
-- name    : ChachaPoly2Kopen.O128.loop_kop2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T17:15:33.106299+00:00
-- url     : https://prove2.me/theorems/404cdfc3-8be0-515c-9393-ba92bdea8210
-- title:
--   ChachaPoly2Kopen.O128.loop_kop2 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Kopen.O128`, with `open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern`):
--
--   ```lean
--   theorem loop_kop2 (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
--       (hal : s1.spAligned = true) (Q : State → Prop)
--       (hx : ∀ s, RInv c s1 0x111c 10 s → Reach c.cpu c.p s Q) :
--       ∀ s, RInv c s1 0xf7c 0 s → Reach c.cpu c.p s Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPoly2Fw.Reach`, `ChachaPoly2Kern.rol8C`, `ChachaPoly2Kopen.Ctx`, `ChachaPoly2Kopen.Hyp`, `ChachaPoly2Kopen.Ctx.p` and `ChachaPoly2Kopen.O128.RInv` (definitions bundle `Kop2000` of this split).
--
--   **Used by.** The proof of `ChachaPoly2Kopen.O128.o128_ok_kop2` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2); after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition)

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_21.hex_8a.Def_Kop2000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPoly2Kopen.O128

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern

theorem loop_kop2 (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, RInv c s1 0x111c 10 s → Reach c.cpu c.p s Q) :
    ∀ s, RInv c s1 0xf7c 0 s → Reach c.cpu c.p s Q := by
  sorry

end ChachaPoly2Kopen.O128
end
