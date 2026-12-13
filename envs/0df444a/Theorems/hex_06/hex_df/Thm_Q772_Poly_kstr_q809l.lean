-- Prove2me | Theorems.hex_06.hex_df.Thm_Q772_Poly_kstr_q809l
-- name    : Q772.Poly.kstr_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:24.604877+00:00
-- url     : https://prove2.me/theorems/06df7f96-6e47-5d2e-827c-2f9606b77421
-- title:
--   Q772.Poly.kstr_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem kstr_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
--       (pcv pc' : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg) (n : BitVec 5) (off ea : BitVec 64)
--       (addr : AddrMode) (haddr : addr = .Offset (.gpr n) off ∨ addr = .UnscaledOffset (.gpr n) off)
--       (v : Bool → BitVec 64) (m' : Bool → Memory)
--       (hdec : decode (word o) = some (.str sz rt addr)) (hc : ∀ b, Code (V b).m)
--       (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30) (hn : (n == 31#5) = false)
--       (hea : ∀ b, (V b).r n + off = ea)
--       (hv : ∀ b, (mk (E b) (V b) pcv).readReg64 rt = v b)
--       (hw : ∀ b, RwN (V b).m ea sz.bytes)
--       (hm : ∀ b, m' b = (V b).m.writeSized sz ea (v b))
--       (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
--       (hpc : pc' = pcv + 4#64 := by decide)
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
--       Reach k s₀ (fun b => mk (E b) (V b) pcv) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.Reach`, `Q772.RwN`, `Q772.word`, `Q772.Poly.Run`, `Q772.Poly.Vw`, `Q772.Poly.mk` and `Q772.Poly.setM` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l` and `Q772.Poly.mulSeg_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kstr_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg) (n : BitVec 5) (off ea : BitVec 64)
    (addr : AddrMode) (haddr : addr = .Offset (.gpr n) off ∨ addr = .UnscaledOffset (.gpr n) off)
    (v : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.str sz rt addr)) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hv : ∀ b, (mk (E b) (V b) pcv).readReg64 rt = v b)
    (hw : ∀ b, RwN (V b).m ea sz.bytes)
    (hm : ∀ b, m' b = (V b).m.writeSized sz ea (v b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  sorry

end Q772.Poly
end
