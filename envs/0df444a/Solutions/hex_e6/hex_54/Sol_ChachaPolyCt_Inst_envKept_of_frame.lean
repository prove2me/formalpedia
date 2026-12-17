-- Prove2me | solution 1 for ChachaPolyCt.Inst.envKept_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:56.769011+00:00
-- url     : https://prove2.me/submissions/25196b58-6465-49ce-a51c-493e1f8a6a75

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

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

/-! ## The shared environment -/

theorem envKept_of_frame_dev {s₀ s : State} {F : BitVec 64 → Prop}
    (hp : ∀ a, s.mem.perm a = s₀.mem.perm a) (hv : ∀ a, s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hb : ∀ a, ¬ F a → s.mem.read8 a = s₀.mem.read8 a) (htp : s.tpidrEl0 = s₀.tpidrEl0)
    (hF : ∀ a, F a → ¬ FrozenStatic a) : EnvKept s₀ s :=
  ⟨htp, fun a _ => ⟨hp a, hv a⟩, fun a ha => hb a (fun h => hF a h ha)⟩

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s₀ s : State} {F : BitVec 64 → Prop}
    (hp : ∀ a, s.mem.perm a = s₀.mem.perm a) (hv : ∀ a, s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hb : ∀ a, ¬ F a → s.mem.read8 a = s₀.mem.read8 a) (htp : s.tpidrEl0 = s₀.tpidrEl0)
    (hF : ∀ a, F a → ¬ FrozenStatic a) : EnvKept s₀ s := by
  apply ChachaPolyCt.Inst.envKept_of_frame_dev <;> assumption

end
