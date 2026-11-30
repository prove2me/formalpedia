-- Prove2me | Theorems.hex_15.hex_55.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_field_of_quotient
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_field_of_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:28.273724+00:00
-- url     : https://prove2.me/theorems/15554dee-8534-599e-9e82-a7b057d0aea0
-- title:
--   Local Class Field: exists field of quotient
-- statement:
--   The Local Class Field construction uses the exists field of quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/BrBound.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/BrBound.lean#L60-L74

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_field_of_quotient (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    [(subG p K L).Normal] (N : Subgroup (GalLK p K L)) :
    ∃ K' : IntermediateField ℚ_[p] (PadicAlgCl p), K ≤ K' ∧ K' ≤ L ∧ FiniteDimensional ℚ_[p] K' ∧
      subG p K K' = N.comap (QuotientGroup.mk' (subG p K L)) ∧ degLK p K K' = N.index := by sorry
