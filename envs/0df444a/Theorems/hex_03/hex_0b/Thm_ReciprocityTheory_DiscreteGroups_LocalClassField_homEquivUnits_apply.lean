-- Prove2me | Theorems.hex_03.hex_0b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_homEquivUnits_apply
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.homEquivUnits_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:36.953934+00:00
-- url     : https://prove2.me/theorems/030b9338-3e6f-4ad3-8abd-e1c28ba60c43
-- title:
--   Local Class Field: hom Equiv Units apply
-- statement:
--   The Local Class Field construction uses the hom Equiv Units apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecAbA.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecAbA.lean#L80-L81

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Function
noncomputable section
variable (A : Type) [AddCommGroup A] [Finite A]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.homEquivUnits_apply (χ : A →+ QZ) (a : A) :
    Multiplicative.toAdd ((homEquivUnits A χ (Multiplicative.ofAdd a) : (Multiplicative QZ)ˣ) : Multiplicative QZ) = χ a := by sorry
