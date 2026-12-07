-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_char_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:12.803044+00:00
-- url     : https://prove2.me/submissions/e535100a-0899-43e1-805c-5f4b3e8a0b6c

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_11.hex_e4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Kummer
import Definitions.hex_15.hex_47.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BaseCase
import Definitions.hex_f2.hex_f6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceA
import Definitions.hex_79.hex_39.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceB
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Theorems.hex_84.hex_d4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_card_character_n_torsion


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
theorem _root_.solution {n : ℕ} (hn : 0 < n) (hμ : ∀ ζ : PadicAlgCl p, ζ ^ n = 1 → ζ ∈ K) :
    Nat.card {χ : charGrp (GK p K) // n • χ = 0} = (powMonoidHom n : Kˣ →* Kˣ).range.index :=
  card_character_n_torsion hn hμ
end ReciprocityTheory.DiscreteGroups.LocalClassField
