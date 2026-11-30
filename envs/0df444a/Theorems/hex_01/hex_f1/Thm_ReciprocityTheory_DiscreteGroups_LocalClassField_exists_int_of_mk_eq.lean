-- Prove2me | Theorems.hex_01.hex_f1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_int_of_mk_eq
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_int_of_mk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:20.342681+00:00
-- url     : https://prove2.me/theorems/01f1d220-69f6-54af-a775-4ae86ad9c03e
-- title:
--   Local Class Field: exists int of mk eq
-- statement:
--   The Local Class Field construction uses the exists int of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPairA.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPairA.lean#L19-L24

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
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
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_int_of_mk_eq {x y : ℚ} (h : (QuotientAddGroup.mk x : QZ) = QuotientAddGroup.mk y) :
    ∃ n : ℤ, (n : ℚ) = x - y := by sorry
