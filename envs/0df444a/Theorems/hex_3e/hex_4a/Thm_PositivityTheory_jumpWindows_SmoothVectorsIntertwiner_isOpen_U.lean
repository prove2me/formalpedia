-- Prove2me | Theorems.hex_3e.hex_4a.Thm_PositivityTheory_jumpWindows_SmoothVectorsIntertwiner_isOpen_U
-- name    : PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.isOpen_U
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:20.410766+00:00
-- url     : https://prove2.me/theorems/3e4af255-dc4f-587b-a66e-8c3b3f5a1537
-- title:
--   Smooth Vectors Intertwiner: is Open U
-- statement:
--   The Smooth Vectors Intertwiner construction uses the is Open U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L44-L52

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_d2.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SmoothVectorsIntertwiner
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
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.SmoothVectorsIntertwiner
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.isOpen_U : IsOpen {M : LieI ι a | IsUnit (Matrix.of M)} := by sorry
