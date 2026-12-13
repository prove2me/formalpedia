-- Prove2me | Theorems.hex_08.hex_9f.Thm_Q772_Poly_ex_cmpi_q809l
-- name    : Q772.Poly.ex_cmpi_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:38.883841+00:00
-- url     : https://prove2.me/theorems/089f829f-49dc-5933-9d2d-a8f93b61b5e3
-- title:
--   Q772.Poly.ex_cmpi_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem ex_cmpi_q809l (E : State) (V : Vw) (pc : BitVec 64) (n : BitVec 5) (imm : BitVec 12)
--       (hn : (n == 31#5) = false) :
--       execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mk E V pc)
--         = mk E (setPs V (cmpf (V.r n) (imm.zeroExtend 64))) (pc + 4#64)
--   ```
--
--   **Definitions.** The statement is written with `Q772.Poly.Vw`, `Q772.Poly.cmpf`, `Q772.Poly.mk` and `Q772.Poly.setPs` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finish_ct_q809l`, `Q794N.exit512_q809l` and `Q794N.loop256_q809l` of this split import it.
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

theorem ex_cmpi_q809l (E : State) (V : Vw) (pc : BitVec 64) (n : BitVec 5) (imm : BitVec 12)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mk E V pc)
      = mk E (setPs V (cmpf (V.r n) (imm.zeroExtend 64))) (pc + 4#64) := by
  sorry

end Q772.Poly
end
