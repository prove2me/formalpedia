-- Prove2me | solution 1 for ChachaPolyCt.Inst.codeAt_wrapSvcState
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:40.124489+00:00
-- url     : https://prove2.me/submissions/0c37b093-d1a0-4720-9b3d-b919215fc49f

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-!
# Instance layer, part A: the loaded image, the shared environment, the static layout

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `ImageLoaded`, code at
`0x1001000`, `EnvOk`/`EnvKept`, the image's fixed static regions and the return-site table.
Lifted from q770 (Env), q772 (Common), q789 (Compose, SealErrBase), q793, q794 (Bridge) and
q812 (Wrap, Calloc4, ReallocC, Frame2, AllocMetaV3_A, Realloc3W).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Helpers -/

/-! ## Layout facts -/

/-! ## Return sites -/

/-! ## Code and the loaded image -/

theorem codeAt_wrapSvcState_dev {S r : State} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (h : Arm64Ct.CodeAt S.mem base code len) :
    Arm64Ct.CodeAt (wrapSvcState S r).mem base code len := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (S.mem.perm (base + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc : (wrapSvcState S r).mem.cells (base + BitVec.ofNat 64 i) =
      S.mem.cells (base + BitVec.ofNat 64 i) := by
    simp only [wrapSvcState, hf, if_true]
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {S r : State} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (h : Arm64Ct.CodeAt S.mem base code len) :
    Arm64Ct.CodeAt (wrapSvcState S r).mem base code len := by
  apply ChachaPolyCt.Inst.codeAt_wrapSvcState_dev <;> assumption

end
