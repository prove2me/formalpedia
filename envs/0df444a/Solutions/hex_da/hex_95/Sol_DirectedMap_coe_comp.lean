-- Prove2me | solution 1 for DirectedMap.coe_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:27.930125+00:00
-- url     : https://prove2.me/submissions/b631d509-614f-427d-ae5f-b2e60e781a42

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
variable {α}
namespace DirectedMap
theorem _root_.solution (f : D(β, γ)) (g : D(α, β)) : ⇑(f.comp g) = f ∘ g := rfl
end DirectedMap
