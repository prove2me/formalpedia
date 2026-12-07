-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normGrp_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:29.359398+00:00
-- url     : https://prove2.me/submissions/8caea7b2-3288-4060-a24b-97538be84494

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
import Theorems.hex_04.hex_36.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_index_normGrp
import Theorems.hex_e7.hex_14.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_sup
import Theorems.hex_16.hex_1f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsAbLK_sup
import Theorems.hex_b5.hex_a7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_degLK_pos
import Theorems.hex_27.hex_c4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normGrp_anti
import Theorems.hex_de.hex_e5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_anti
import Theorems.hex_fa.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_le_iff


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
    normGrp p K L' ≤ normGrp p K L ↔ L ≤ L' := by
  refine ⟨fun h => ?_, fun h => normGrp_anti hL'.fin hL.le h⟩
  have h1 : normGrp p K (L ⊔ L') = normGrp p K L' := by rw [normGrp_sup hK hL hL', inf_eq_right.2 h]
  have h2 : degLK p K (L ⊔ L') = degLK p K L' := by
    rw [← index_normGrp hK (hL.sup hL'), ← index_normGrp hK hL', h1]
  have hle : subG p K (L ⊔ L') ≤ subG p K L' := subG_anti le_sup_right
  have h3 := Subgroup.relIndex_mul_index hle
  have h4 : (subG p K (L ⊔ L')).relIndex (subG p K L') = 1 :=
    Nat.eq_of_mul_eq_mul_right (degLK_pos (K := K) hL'.fin) (by rw [one_mul]; exact h3.trans h2)
  have h5 : subG p K L' ≤ subG p K L := (Subgroup.relIndex_eq_one.1 h4).trans (subG_anti le_sup_left)
  have := (subG_le_iff hL.le).1 h5
  rwa [sup_eq_right.2 hL'.le] at this
end ReciprocityTheory.DiscreteGroups.LocalClassField
