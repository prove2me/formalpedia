-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.pairBr_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:53:54.788428+00:00
-- url     : https://prove2.me/submissions/63e3a5b0-8acb-432b-b409-e1c959ffac76

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Theorems.hex_34.hex_3b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_add_right
import Theorems.hex_0d.hex_6d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique
import Theorems.hex_a9.hex_b2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isPairClass_pairBr
import Theorems.hex_20.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsInv_unique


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
theorem _root_.solution (a : Kˣ) (χ ψ : charGrp (GK p K)) :
    pairBr p K a (χ + ψ) = pairBr p K a χ + pairBr p K a ψ :=
  IsPairClass.unique (isPairClass_pairBr a (χ + ψ)) ((isPairClass_pairBr a χ).add_right (isPairClass_pairBr a ψ))
end ReciprocityTheory.DiscreteGroups.LocalClassField
