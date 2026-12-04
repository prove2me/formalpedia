-- Prove2me | Theorems.hex_22.hex_b3.Thm_ChachaPoly2Kopen_TL_tail128_kop2
-- name    : ChachaPoly2Kopen.TL.tail128_kop2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T17:15:20.863234+00:00
-- url     : https://prove2.me/theorems/22b3babd-bb13-5834-875c-f453d6569b8c
-- title:
--   ChachaPoly2Kopen.TL.tail128_kop2 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Kopen.TL`, with `open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern KM O128 ML TM`):
--
--   ```lean
--   theorem tail128_kop2 (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k : Nat} (X : State) (C : Core c k X)
--       (hpc : X.pc = c.pcAt 0xa0c) (hk : k % 64 = 0) (hkn : k + 64 < c.n) (hle : c.n - k ≤ 128)
--       (hx3 : X.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k)
--       (hx4 : X.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16)) (hpo : Poly c (c.x.take k) X) :
--       Reach c.cpu c.p X c.Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPoly2Fw.Reach`, `ChachaPoly2Kopen.Ctx`, `ChachaPoly2Kopen.Hyp`, `ChachaPoly2Kopen.KT64`, `ChachaPoly2Kopen.Poly`, `ChachaPoly2Kopen.Ctx.Q`, `ChachaPoly2Kopen.Ctx.n`, `ChachaPoly2Kopen.Ctx.p`, `ChachaPoly2Kopen.Ctx.pcAt`, `ChachaPoly2Kopen.Ctx.x` and `ChachaPoly2Kopen.ML.Core` (definitions bundle `Kop2000` of this split).
--
--   **Used by.** The proof of `ChachaPoly2Kopen.tail_ok_kop2` of this split imports it.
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
set_option maxHeartbeats 4000000

namespace ChachaPoly2Kopen.TL

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern KM O128 ML TM

theorem tail128_kop2 (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k : Nat} (X : State) (C : Core c k X)
    (hpc : X.pc = c.pcAt 0xa0c) (hk : k % 64 = 0) (hkn : k + 64 < c.n) (hle : c.n - k ≤ 128)
    (hx3 : X.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k)
    (hx4 : X.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16)) (hpo : Poly c (c.x.take k) X) :
    Reach c.cpu c.p X c.Q := by
  sorry

end ChachaPoly2Kopen.TL
end
