-- Prove2me | solution 1 for ChachaPolyCt.Inst.osslHookBytes_image
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:14.336902+00:00
-- url     : https://prove2.me/submissions/eb7227b0-1c1b-4151-a0cd-51c9bce2aee5

import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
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

theorem osslHookBytes_image_dev {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [InRange, OsslHookBytes, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *; omega

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  apply ChachaPolyCt.Inst.osslHookBytes_image_dev <;> assumption

end
