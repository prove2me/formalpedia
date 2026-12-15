-- Prove2me | Theorems.hex_42.hex_e8.Thm_Q812AM3_b2OkX_q837l
-- name    : Q812AM3.b2OkX_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:48.238523+00:00
-- url     : https://prove2.me/theorems/42e8996a-bf76-5db3-81f6-c3dc06611bf0
-- title:
--   Q812AM3.b2OkX_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AM3`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812C (TR upd fsub64 fsub32)`, `open Q812L2`, `open Q812CF4 (Ag ML )`):
--
--   ```lean
--   theorem b2OkX_q837l {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
--       (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
--       (hav : p.st.availMetaAreas = 0) (hcb0 : p.st.ctxBrk ≠ 0#64) (hcbm : p.st.ctxBrk ≠ -1#64)
--       (hG1 : p.st.ctxBrk.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
--       (hG2 : (rM1 (fM (s false) (fB (s false).sp)) (VV0X s X p.st.availMetaCount false) (fB (s false).sp)).canMap
--           p.st.ctxBrk (4096 + BRK_GUARD_GAP) = true)
--       (v1 : Bool → BitVec 5 → BitVec 64) (T : Bool → State)
--       (h1 : ∀ b, v1 b 1#5 = 0x1011218#64) (h24 : ∀ b, v1 b 24#5 = 4096#64)
--       (hhi1 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 24#5 → v1 b j = VV0X s X p.st.availMetaCount b j)
--       (hT : ∀ b, SV (s b) (T b) 0x100bd28#64 (fB (s false).sp)
--           ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).mapZero
--             p.st.ctxBrk 4096)
--           (b2V (v1 b) p.st.ctxBrk) (some (fsub64 (p.st.ctxBrk + 4096#64) (p.st.ctxBrk + 4096#64)))
--           (brkOs (s b).os p.st.ctxBrk)) :
--       TR k s T (QA env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q812AM3.AC`, `Q812AM3.QA`, `Q812AM3.VV0X`, `Q812AM3.b2V`, `Q812AM3.brkOs`, `Q812AM3.fB`, `Q812AM3.fM`, `Q812AM3.rM1`, `Q812C.TR`, `Q812C.fsub64` and `Q812L2.SV` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.ml2_allocMetaOk_v4` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {X : Bool → BitVec 64}

set_option maxHeartbeats 2000000 in
theorem b2OkX_q837l {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb0 : p.st.ctxBrk ≠ 0#64) (hcbm : p.st.ctxBrk ≠ -1#64)
    (hG1 : p.st.ctxBrk.toNat + 4096 + BRK_GUARD_GAP ≤ USER_VA_LIMIT)
    (hG2 : (rM1 (fM (s false) (fB (s false).sp)) (VV0X s X p.st.availMetaCount false) (fB (s false).sp)).canMap
        p.st.ctxBrk (4096 + BRK_GUARD_GAP) = true)
    (v1 : Bool → BitVec 5 → BitVec 64) (T : Bool → State)
    (h1 : ∀ b, v1 b 1#5 = 0x1011218#64) (h24 : ∀ b, v1 b 24#5 = 4096#64)
    (hhi1 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 24#5 → v1 b j = VV0X s X p.st.availMetaCount b j)
    (hT : ∀ b, SV (s b) (T b) 0x100bd28#64 (fB (s false).sp)
        ((rM1 (fM (s b) (fB (s false).sp)) (VV0X s X p.st.availMetaCount b) (fB (s false).sp)).mapZero
          p.st.ctxBrk 4096)
        (b2V (v1 b) p.st.ctxBrk) (some (fsub64 (p.st.ctxBrk + 4096#64) (p.st.ctxBrk + 4096#64)))
        (brkOs (s b).os p.st.ctxBrk)) :
    TR k s T (QA env p s) := by
  sorry

end

end Q812AM3
end
