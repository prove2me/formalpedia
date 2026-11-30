-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.eK_dvd_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:10:53.531203+00:00
-- url     : https://prove2.me/submissions/063ba3ac-a35e-4fe7-8f51-c36fa556a5a6

import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Definitions.hex_ea.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsC
import Theorems.hex_cf.hex_2f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valueGroup_mono
import Theorems.hex_b6.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_one_mem_valueGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (h : K ≤ L) : eK p K ∣ eK p L :=
  ⟨_, (AddSubgroup.relIndex_mul_relIndex (AddSubgroup.zmultiples (1 : ℝ)) (valueGroup p K) (valueGroup p L)
    (AddSubgroup.zmultiples_le_of_mem (one_mem_valueGroup p K)) (valueGroup_mono p h)).symm⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField
