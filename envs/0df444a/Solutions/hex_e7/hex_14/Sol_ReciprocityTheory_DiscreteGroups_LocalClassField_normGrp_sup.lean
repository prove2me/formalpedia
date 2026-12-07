-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:16.163605+00:00
-- url     : https://prove2.me/submissions/4f62802c-4559-4c28-b330-7ec25459e022

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_a6.hex_6f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecUnr
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_dc.hex_b6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecFunct
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_68.hex_bc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbC
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Theorems.hex_c5.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_TrivOn_of_le
import Theorems.hex_d3.hex_a0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_of_le
import Theorems.hex_a9.hex_5d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_isRecip
import Theorems.hex_e7.hex_7c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_mem_subG_iff
import Theorems.hex_b5.hex_b8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_of_le
import Theorems.hex_16.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_sup
import Theorems.hex_5f.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_subG_iff
import Theorems.hex_62.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_sup_eq_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) {L' : IntermediateField ℚ_[p] (PadicAlgCl p)} (hL : IsAbLK p K L) (hL' : IsAbLK p K L') :
    normGrp p K (L ⊔ L') = normGrp p K L ⊓ normGrp p K L' := by
  ext a
  obtain ⟨g, hg⟩ := exists_isRecip (hL.sup hL') a
  rw [Subgroup.mem_inf, ← hg.mem_subG_iff hK (hL.sup hL'), ← (hg.of_le le_sup_left).mem_subG_iff hK hL,
    ← (hg.of_le le_sup_right).mem_subG_iff hK hL', subG_sup_eq_inf, Subgroup.mem_inf]
end ReciprocityTheory.DiscreteGroups.LocalClassField
