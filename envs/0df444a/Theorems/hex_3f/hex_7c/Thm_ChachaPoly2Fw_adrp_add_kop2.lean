-- Prove2me | Theorems.hex_3f.hex_7c.Thm_ChachaPoly2Fw_adrp_add_kop2
-- name    : ChachaPoly2Fw.adrp_add_kop2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T17:14:53.430379+00:00
-- url     : https://prove2.me/theorems/3f7cd37c-049d-540f-bfaa-060dd9a3fe9e
-- title:
--   ChachaPoly2Fw.adrp_add_kop2 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Fw`, with `open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2`):
--
--   ```lean
--   theorem adrp_add_kop2 {pl : Placement} {ex : String → Option (State → State)}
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
--   **Definitions.** The statement is written with `ChachaPoly2Fw.P`, `ChachaPoly2Fw.Reach`, `ChachaPoly2Fw.T`, `ChachaPoly2Fw.mkS` and `ChachaPoly2Fw.upd` (definitions bundle `Kop2000` of this split).
--
--   **Used by.** The proofs of `ChachaPoly2Kopen.Entry.entry_ok_kop2` and `ChachaPoly2Kopen.ML.setup_kop2` of this split import it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2); after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition)

import Mathlib.Tactic.IntervalCases
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_21.hex_8a.Def_Kop2000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem adrp_add_kop2 {pl : Placement} {ex : String → Option (State → State)}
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

end ChachaPoly2Fw
end
