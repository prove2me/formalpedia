-- Prove2me | Theorems.hex_3b.hex_85.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteIndex_of_isOpen_of_vK
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.finiteIndex_of_isOpen_of_vK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:16:23.882283+00:00
-- url     : https://prove2.me/theorems/3b852bff-23a3-5635-b0df-0a10a22b8fc7
-- title:
--   Local Class Field: finite Index of is Open of v K
-- statement:
--   The Local Class Field construction uses the finite Index of is Open of v K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpenB.lean#L82-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormOpenB.lean#L82-L118

import Mathlib
import Definitions.hex_f8.hex_1b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecDefs
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_ec.hex_dc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpenB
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.finiteIndex_of_isOpen_of_vK (hK : FiniteDimensional ℚ_[p] K) (H : Subgroup Kˣ)
    (hH : IsOpen (H : Set Kˣ)) {x : Kˣ} (hx : x ∈ H) (hv : vK p K x ≠ 0) : H.FiniteIndex := by sorry
