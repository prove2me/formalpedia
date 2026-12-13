-- Prove2me | Theorems.hex_19.hex_5f.Thm_Q772_Poly_kldpX_sp_q809l
-- name    : Q772.Poly.kldpX_sp_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:24.4725+00:00
-- url     : https://prove2.me/theorems/195f30e7-20ef-5fff-87aa-527af9568cd2
-- title:
--   Q772.Poly.kldpX_sp_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem kldpX_sp_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
--       (pcv pc' : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off ea : BitVec 64)
--       (v1 v2 : Bool → BitVec 64)
--       (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
--       (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
--       (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
--       (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
--       (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
--       (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
--       (hpc : pc' = pcv + 4#64 := by decide)
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
--       Reach k s₀ (fun b => mk (E b) (V b) pcv) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.Reach`, `Q772.word`, `Q772.Poly.Run`, `Q772.Poly.Vw`, `Q772.Poly.mk` and `Q772.Poly.setR` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l` and `Q772.Poly.finish_ct_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kldpX_sp_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  sorry

end Q772.Poly
end
