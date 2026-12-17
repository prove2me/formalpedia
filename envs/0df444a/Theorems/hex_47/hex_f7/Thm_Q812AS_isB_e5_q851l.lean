-- Prove2me | Theorems.hex_47.hex_f7.Thm_Q812AS_isB_e5_q851l
-- name    : Q812AS.isB_e5_q851l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T14:56:28.3966+00:00
-- url     : https://prove2.me/theorems/47f730ed-5477-55ca-8b09-7b21c0f72aae
-- title:
--   Q812AS.isB_e5_q851l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocSlotOk_v3`, carved for this platform from the Lean development *Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AS`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812L2`, `open Q812C (TR upd fsub32 fsub64)`):
--
--   ```lean
--   theorem isB_e5_q851l (X : MallocngState) (sc : Nat) (h7 : 7 ≤ sc) (h38 : sc ≤ 38) :
--       (if (bOf X sc).toNat ≤ 99 then 0#64 else 1#64) = (if isBnc X sc then 1#64 else 0#64) ∧
--       (if 99 < (bOf X sc).toNat then 0#64 else 1#64) = (if isBnc X sc then 0#64 else 1#64)
--   ```
--
--   **Definitions.** The statement is written with `Q812AS.bOf` and `Q812AS.isBnc` (definitions bundle `Q851L000` of this split).
--
--   **Used by.** The proof of `Q812AS.VM.VX.grpMap_of_q851l` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem isB_e5_q851l (X : MallocngState) (sc : Nat) (h7 : 7 ≤ sc) (h38 : sc ≤ 38) :
    (if (bOf X sc).toNat ≤ 99 then 0#64 else 1#64) = (if isBnc X sc then 1#64 else 0#64) ∧
    (if 99 < (bOf X sc).toNat then 0#64 else 1#64) = (if isBnc X sc then 0#64 else 1#64) := by
  sorry

end Q812AS
end
