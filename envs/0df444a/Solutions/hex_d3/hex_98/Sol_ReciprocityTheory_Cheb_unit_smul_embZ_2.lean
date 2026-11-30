-- Prove2me | solution 2 for ReciprocityTheory.Cheb.unit_smul_embZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:52:34.818465+00:00
-- url     : https://prove2.me/submissions/14d78a88-ca8d-41e8-b378-3e6ff515dffb

import Definitions.hex_00.hex_1b.Def_ReciprocityTheory_Chebotarev_Ucoord
import Definitions.hex_6e.hex_fd.Def_ReciprocityTheory_Chebotarev_DiscreteTopologyLatOf
import Theorems.hex_1b.hex_89.Thm_ReciprocityTheory_Cheb_embZ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.Units
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.Cheb
theorem _root_.solution (u : (𝓞 E)ˣ) (α : 𝓞 E) : u • embZ α = embZ ((u : 𝓞 E) * α) := by
  rw [unitSMul_smul, embZ_apply, embZ_apply, ← map_mul]
  rfl
end ReciprocityTheory.Cheb
