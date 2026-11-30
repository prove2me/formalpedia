-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.eK_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:49:37.205546+00:00
-- url     : https://prove2.me/submissions/74540528-7d7a-4740-8132-b0ffd35d2df3

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Theorems.hex_6f.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_relIndex_pos_of_le_zmultiples
import Theorems.hex_b6.hex_87.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_one_mem_valueGroup
import Theorems.hex_2d.hex_b8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valueGroup_le_of_finiteDimensional
import Theorems.hex_ef.hex_0a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finDim_extendScalars_of_le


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
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) : 0 < eK p K := by
  have := finDim_extendScalars_of_le p hK (bot_le : ⊥ ≤ K)
  exact relIndex_pos_of_le_zmultiples _ (one_mem_valueGroup p K) Module.finrank_pos
    (valueGroup_le_of_finiteDimensional p K hK)
end ReciprocityTheory.DiscreteGroups.LocalClassField
