-- Prove2me | Theorems.hex_03.hex_ab.Thm_Q770_i_addi_q807s
-- name    : Q770.i_addi_q807s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T18:44:14.865942+00:00
-- url     : https://prove2.me/theorems/03abeb89-1575-55d1-b58c-760f56fcfaca
-- title:
--   Q770.i_addi_q807s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk`, carved for this platform from the Lean development *Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem i_addi_q807s (he : Entry e) (o : Nat) (d n : BitVec 5) (imm : BitVec 12) (v : BitVec 64)
--       (hc : Code m)
--       (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
--       (hdec : decode (word o) = some (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false))
--       (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
--       (hv : (evalAddSub .W64 .ADD (r n) (imm.zeroExtend 64) none) = (v, none))
--       (hrest : Run k e (mk e (upd r d v) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
--       Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr)
--   ```
--
--   **Definitions.** The statement is written with `Q770.Code`, `Q770.Entry`, `Q770.Run`, `Q770.SpLe`, `Q770.mk`, `Q770.upd` and `Q770.word` (definitions bundle `Q807S000` of this split).
--
--   **Used by.** The proof of `Q770.exit_run_q807s` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_f2.hex_32.Def_Q807S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (k : State → State) (e : State)

variable {k e}

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

variable {s' : State} {tr : List Effect}

theorem i_addi_q807s (he : Entry e) (o : Nat) (d n : BitVec 5) (imm : BitVec 12) (v : BitVec 64)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false))
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hv : (evalAddSub .W64 .ADD (r n) (imm.zeroExtend 64) none) = (v, none))
    (hrest : Run k e (mk e (upd r d v) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  sorry

end Forms

end Q770
end
