-- Prove2me | Theorems.hex_28.hex_41.Thm_ChachaPolyKseal_t16_ok_ksl
-- name    : ChachaPolyKseal.t16_ok_ksl
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:21:15.860673+00:00
-- url     : https://prove2.me/theorems/284155aa-f715-52e6-ab34-4d92244d72ac
-- title:
--   ChachaPolyKseal.t16_ok_ksl: intermediate lemma of Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 kernel: entry, 128-byte path, 5-block set-up, main loop, 64/16-byte tails, last partial block with extra ciphertext, extra-ciphertext hash, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyKseal`):
--
--   ```lean
--   theorem t16_ok_ksl (c : Ctx) (hc : Hyp c) (hh : KHx c) : KT16 c
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyKseal.Ctx`, `ChachaPolyKseal.Hyp`, `ChachaPolyKseal.KHx` and `ChachaPolyKseal.KT16` (definitions bundle `Ksl000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 kernel: entry, 128-byte path, 5-block set-up, main loop, 64/16-byte tails, last partial block with extra ciphertext, extra-ciphertext hash, finalize), Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_d7.hex_ac.Def_Ksl000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyKseal

theorem t16_ok_ksl (c : Ctx) (hc : Hyp c) (hh : KHx c) : KT16 c := by
  sorry

end ChachaPolyKseal
end
