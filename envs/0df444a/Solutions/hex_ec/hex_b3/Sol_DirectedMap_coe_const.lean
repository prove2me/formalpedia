-- Prove2me | solution 1 for DirectedMap.coe_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:14:26.663911+00:00
-- url     : https://prove2.me/submissions/14844e2a-c132-40c9-a0d2-730b2335c2f1

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map

set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)
namespace DirectedMap
theorem _root_.solution (b : β) : ⇑(const α b) = Function.const α b := rfl
end DirectedMap
