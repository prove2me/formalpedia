-- Prove2me | Theorems.hex_32.hex_4b.Thm_ChachaPolyKopen_TL_tail128_kop
-- name    : ChachaPolyKopen.TL.tail128_kop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:44:51.182109+00:00
-- url     : https://prove2.me/theorems/324b8b78-f8e6-5fe5-a43b-787e9091a427
-- title:
--   ChachaPolyKopen.TL.tail128_kop: intermediate lemma of Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyKopen.TL`, with `open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern KM O128 ML TM`):
--
--   ```lean
--   theorem tail128_kop (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k : Nat} (X : State) (C : Core c k X)
--       (hpc : X.pc = c.pcAt 0xa0c) (hk : k % 64 = 0) (hkn : k + 64 < c.n) (hle : c.n - k ≤ 128)
--       (hx3 : X.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k)
--       (hx4 : X.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16)) (hpo : Poly c (c.x.take k) X) :
--       Reach c.cpu c.p X c.Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyFw.Reach`, `ChachaPolyKopen.Ctx`, `ChachaPolyKopen.Hyp`, `ChachaPolyKopen.KT64`, `ChachaPolyKopen.Poly`, `ChachaPolyKopen.Ctx.Q`, `ChachaPolyKopen.Ctx.n`, `ChachaPolyKopen.Ctx.p`, `ChachaPolyKopen.Ctx.pcAt`, `ChachaPolyKopen.Ctx.x` and `ChachaPolyKopen.ML.Core` (definitions bundle `Kop000` of this split).
--
--   **Used by.** The proof of `ChachaPolyKopen.tail_ok_kop` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_9c.hex_b9.Def_Kop000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPolyKopen.TL

open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern KM O128 ML TM

theorem tail128_kop (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k : Nat} (X : State) (C : Core c k X)
    (hpc : X.pc = c.pcAt 0xa0c) (hk : k % 64 = 0) (hkn : k + 64 < c.n) (hle : c.n - k ≤ 128)
    (hx3 : X.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k)
    (hx4 : X.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16)) (hpo : Poly c (c.x.take k) X) :
    Reach c.cpu c.p X c.Q := by
  sorry

end ChachaPolyKopen.TL
end
