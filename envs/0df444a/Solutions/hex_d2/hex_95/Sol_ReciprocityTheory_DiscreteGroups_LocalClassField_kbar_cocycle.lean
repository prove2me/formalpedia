-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.kbar_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T14:57:52.924142+00:00
-- url     : https://prove2.me/submissions/22f02e9f-8e0e-40e8-ab8b-4aba5a5b286a

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_f4.hex_31.Def_ReciprocityTheory_GroupCohomology_FiveTerm
import Definitions.hex_15.hex_7c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KbarRepContAction
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Theorems.hex_1f.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbar_cocycle_subgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (f : GK p K → KbarMult p) (hf : Continuous f)
    (hc : ∀ g h, f (g * h) = f g + kbarRep p K g (f h)) :
    ∃ m : KbarMult p, ∀ h, f h = kbarRep p K h m - m := by
  obtain ⟨m, hm⟩ := kbar_cocycle_subgroup p K ⊤ (fun h => f h.1) (hf.comp continuous_subtype_val)
    (fun g h => hc g.1 h.1)
  exact ⟨m, fun h => hm ⟨h, Subgroup.mem_top h⟩⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
