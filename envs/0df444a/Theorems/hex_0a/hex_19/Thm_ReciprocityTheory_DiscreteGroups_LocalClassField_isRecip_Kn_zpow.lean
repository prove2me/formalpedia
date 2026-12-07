-- Prove2me | Theorems.hex_0a.hex_19.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isRecip_Kn_zpow
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.isRecip_Kn_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:20.517399+00:00
-- url     : https://prove2.me/theorems/0a190978-7581-505d-aa07-109dabe8c9f3
-- title:
--   Local Class Field: is Recip Kn zpow
-- statement:
--   The Local Class Field construction uses the is Recip Kn zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecArtin.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecArtin.lean#L91-L94

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.isRecip_Kn_zpow (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : 0 < n) (a : Kˣ) :
    IsRecip p K (Kn p K n) a (frobK p K ^ vK p K a) := by sorry
