-- Prove2me | solution 1 for Nikodym.IsNikodym.exists_privateFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:11:29.381562+00:00
-- url     : https://prove2.me/submissions/07db3b77-a480-4142-81cf-6923584cd223

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
namespace Nikodym.LowerBound
namespace _root_.Nikodym.IsNikodym
theorem _root_.solution [DecidableEq (Fin d → F)]
    {N : Finset (Fin d → F)} (hN : IsNikodym N) :
    Nonempty (PrivateFamily F d ↥(univ \ N)) := by
  choose v hv hvN using hN
  refine ⟨⟨Subtype.val, fun x ↦ v x, fun x ↦ hv x, ?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ t (h : y = x + t • v x)
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at h
    exact Subtype.ext h
  · exact absurd (h ▸ hvN x t ht) (mem_sdiff.mp hy).2
end _root_.Nikodym.IsNikodym
end Nikodym.LowerBound
