-- Prove2me | Theorems.hex_0d.hex_24.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pairK_nsmul
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_nsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:21.718313+00:00
-- url     : https://prove2.me/theorems/0d24e1d9-767d-5e95-ac6c-21610bc66711
-- title:
--   Local Class Field: pair K nsmul
-- statement:
--   The Local Class Field construction uses the pair K nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L109-L112

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.pairK_nsmul (a : Kˣ) (n : ℕ) (χ : charGrp (GK p K)) : pairK p K a (n • χ) = n • pairK p K a χ := by sorry
