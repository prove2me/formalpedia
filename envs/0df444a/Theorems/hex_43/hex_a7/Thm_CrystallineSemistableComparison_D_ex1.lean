-- Prove2me | Theorems.hex_43.hex_a7.Thm_CrystallineSemistableComparison_D_ex1
-- name    : CrystallineSemistableComparison.D.ex1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:14.165971+00:00
-- url     : https://prove2.me/theorems/43a74c10-d83c-504b-ace9-10a4488969f2
-- title:
--   D: ex1
-- statement:
--   The D construction uses the ex1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L147-L149

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]

theorem CrystallineSemistableComparison.D.ex1 (h : RGr l) (A : PAlg l) (n r : ℕ) (y : (FilF l n r).obj A) (x : A.W)
    (hx : fv y - A.toAcr n x * A.dxi n r ∈ A.Fil n (r + 1)) (hy : grF h A n r y = 0) : y ∈ Set.range (incF A n r) := by sorry
