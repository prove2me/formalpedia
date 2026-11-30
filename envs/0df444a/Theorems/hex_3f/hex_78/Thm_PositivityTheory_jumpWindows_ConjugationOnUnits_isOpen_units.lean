-- Prove2me | Theorems.hex_3f.hex_78.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_isOpen_units
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.isOpen_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:31:26.49108+00:00
-- url     : https://prove2.me/theorems/3f78e1a8-bd8f-5d7d-a605-2a018247878a
-- title:
--   Conjugation On Units: is Open units
-- statement:
--   The Conjugation On Units construction uses the is Open units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L32-L37

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.isOpen_units : IsOpen {M : LieI ι a | IsUnit (Matrix.of M)} := by sorry
