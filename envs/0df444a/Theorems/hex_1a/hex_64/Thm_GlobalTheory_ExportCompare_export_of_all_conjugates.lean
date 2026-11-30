-- Prove2me | Theorems.hex_1a.hex_64.Thm_GlobalTheory_ExportCompare_export_of_all_conjugates
-- name    : GlobalTheory.ExportCompare.export_of_all_conjugates
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:10:41.419901+00:00
-- url     : https://prove2.me/theorems/1a64c798-d821-5f00-bf8b-f73df82651a5
-- title:
--   Export Compare: export of all conjugates
-- statement:
--   The Export Compare construction uses the export of all conjugates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L741-L743
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L741-L743

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.ExportCompare.export_of_all_conjugates {D : Formalism.BasicNotions.D7} {bkP : Formalism.MainNotions.BlochKatoReduction.BK D} {E : Formalism.MainNotions.IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ}
    (h : ExportAllConjugates D bkP E N0) : Formalism.MainNotions.IntegralHeckeForms.aux₃ D bkP E N0 := by sorry
