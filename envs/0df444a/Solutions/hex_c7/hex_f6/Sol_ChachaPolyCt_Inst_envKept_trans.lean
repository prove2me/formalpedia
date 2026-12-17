-- Prove2me | solution 1 for ChachaPolyCt.Inst.envKept_trans
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:28:35.837263+00:00
-- url     : https://prove2.me/submissions/f2246979-efcd-476f-9b1a-72855490b074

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

theorem envKept_trans_dev {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, fun x hx => ⟨(h₂.2.1 x hx).1.trans (h₁.2.1 x hx).1,
    (h₂.2.1 x hx).2.trans (h₁.2.1 x hx).2⟩, fun x hx => (h₂.2.2 x hx).trans (h₁.2.2 x hx)⟩

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ := by
  apply ChachaPolyCt.Inst.envKept_trans_dev <;> assumption

end
