-- Prove2me | Theorems.hex_1e.hex_bb.Thm_ChachaPolyFw_adrp_add_kop
-- name    : ChachaPolyFw.adrp_add_kop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:44:41.33381+00:00
-- url     : https://prove2.me/theorems/1ebb1c0b-437f-5d32-af37-080d5efc9e44
-- title:
--   ChachaPolyFw.adrp_add_kop: intermediate lemma of Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyFw`, with `open Arm64 Arm64.Obj ChachaPolyBoringssl`):
--
--   ```lean
--   theorem adrp_add_kop {pl : Placement} {ex : String → Option (State → State)}
--       (hP : bsslAeadLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
--       (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
--       (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
--       (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
--       {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
--       {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
--       (hCL : (P pl ex).CodeLoaded m)
--       (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
--         (upd r n (T.target pl r1)) sp ps m v) Q) :
--       Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyFw.P`, `ChachaPolyFw.Reach`, `ChachaPolyFw.T`, `ChachaPolyFw.mkS` and `ChachaPolyFw.upd` (definitions bundle `Kop000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyKopen.Entry.entry_ok_kop` and `ChachaPolyKopen.ML.setup_kop` of this split import it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Tactic.IntervalCases
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_9c.hex_b9.Def_Kop000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl

theorem adrp_add_kop {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  sorry

end ChachaPolyFw
end
