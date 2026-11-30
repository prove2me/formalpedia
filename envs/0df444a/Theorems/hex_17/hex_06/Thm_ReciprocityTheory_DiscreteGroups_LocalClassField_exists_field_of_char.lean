-- Prove2me | Theorems.hex_17.hex_06.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_field_of_char
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_field_of_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:39:56.668502+00:00
-- url     : https://prove2.me/theorems/17066520-1cf1-59ac-b46a-c047e16ea3e1
-- title:
--   Local Class Field: exists field of char
-- statement:
--   The Local Class Field construction uses the exists field of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclic.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclic.lean#L27-L30

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_field_of_char (hK : FiniteDimensional ℚ_[p] K) (χ : charGrp (GK p K)) :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧ ∀ g, χ.1 (Additive.ofMul g) = 0 ↔ g ∈ subG p K L := by sorry
