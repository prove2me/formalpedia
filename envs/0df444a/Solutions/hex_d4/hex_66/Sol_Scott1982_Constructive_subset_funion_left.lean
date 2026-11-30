-- Prove2me | solution 1 for Scott1982.Constructive.subset_funion_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:27.938494+00:00
-- url     : https://prove2.me/submissions/ffce07ec-0906-459e-bffc-f900432a3f4a

import Mathlib.Data.Finset.Basic
import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion

set_option autoImplicit true
open Scott1982 Scott1982.Constructive
variable {α : Type*} [DecidableEq α]
namespace Scott1982.Constructive
theorem _root_.solution (u v : Finset α) : u ⊆ u ∪' v := fun _ hx => mem_funion.2 (Or.inl hx)
end Scott1982.Constructive
