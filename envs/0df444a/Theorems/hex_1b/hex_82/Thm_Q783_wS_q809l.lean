-- Prove2me | Theorems.hex_1b.hex_82.Thm_Q783_wS_q809l
-- name    : Q783.wS_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:52.121379+00:00
-- url     : https://prove2.me/theorems/1b82c0b6-8df9-5b25-b750-059c10339dc8
-- title:
--   Q783.wS_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt Q772`):
--
--   ```lean
--   theorem wS_q809l (o : Nat) (i : Instr) (eff : List Effect) {R R' : Bool → RegFile}
--       {M M' : Bool → Memory} {pc pc' : BitVec 64} {ps ps' : Bool → PState}
--       (hdec : decode (word o) = some i)
--       (hX : ∀ b, (X b).status = .Running ∧ (X b).dit = true) (hc : ∀ b, Code (M b))
--       (hra : ∀ b, pc ≠ (Fk b).regs.read 30)
--       (hx : ∀ b, execInstPure i (tw X R M pc ps b) = tw X R' M' pc' ps' b)
--       (he : ∀ b, instEffects (tw X R M pc ps b) (tw X R' M' pc' ps' b) i = eff) (hcl : Clean eff)
--       (h : Reach k Fk (tw X R' M' pc' ps') Q)
--       (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
--       (hi : i ≠ .system false 0#16 := by decide) :
--       Reach k Fk (tw X R M pc ps) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Clean`, `Q772.Code`, `Q772.Reach`, `Q772.word` and `Q783.tw` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `Q783.c7_ok_q809l` and `Q783.pro_ok_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

theorem wS_q809l (o : Nat) (i : Instr) (eff : List Effect) {R R' : Bool → RegFile}
    {M M' : Bool → Memory} {pc pc' : BitVec 64} {ps ps' : Bool → PState}
    (hdec : decode (word o) = some i)
    (hX : ∀ b, (X b).status = .Running ∧ (X b).dit = true) (hc : ∀ b, Code (M b))
    (hra : ∀ b, pc ≠ (Fk b).regs.read 30)
    (hx : ∀ b, execInstPure i (tw X R M pc ps b) = tw X R' M' pc' ps' b)
    (he : ∀ b, instEffects (tw X R M pc ps b) (tw X R' M' pc' ps' b) i = eff) (hcl : Clean eff)
    (h : Reach k Fk (tw X R' M' pc' ps') Q)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    Reach k Fk (tw X R M pc ps) Q := by
  sorry

end Q783
end
