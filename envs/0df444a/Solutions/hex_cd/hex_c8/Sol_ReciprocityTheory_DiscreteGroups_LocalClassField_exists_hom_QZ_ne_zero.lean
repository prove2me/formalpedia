-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_hom_QZ_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:11:21.181496+00:00
-- url     : https://prove2.me/submissions/aafe96fa-0ccb-43ca-85ba-c6b059d11a6d

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Theorems.hex_03.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_homEquivUnits_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Function
noncomputable section
variable (A : Type) [AddCommGroup A] [Finite A]
variable {A}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {a : A} (ha : a ≠ 0) : ∃ χ : A →+ QZ, χ a ≠ 0 := by
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative A) (Multiplicative QZ)
    (a := Multiplicative.ofAdd a) (fun h => ha (Multiplicative.ofAdd.injective h))
  refine ⟨(homEquivUnits A).symm φ, fun h => hφ ?_⟩
  rw [← homEquivUnits_apply, Equiv.apply_symm_apply] at h
  exact Units.ext (Multiplicative.toAdd.injective h)
end ReciprocityTheory.DiscreteGroups.LocalClassField
