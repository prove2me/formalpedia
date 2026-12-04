-- Prove2me | Theorems.hex_15.hex_cd.Thm_CrystallineSemistableComparison_D_fil0Inclusion_map
-- name    : CrystallineSemistableComparison.D.fil0Inclusion_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:17.304081+00:00
-- url     : https://prove2.me/theorems/15cd0c14-d3b8-55f2-8a46-b1de00353d12
-- title:
--   D: fil0 Inclusion map
-- statement:
--   The D construction uses the fil0 Inclusion map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L198-L199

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

theorem CrystallineSemistableComparison.D.fil0Inclusion_map {A B : PAlg l} (f : A ⟶ B) (n : ℕ) (z : (FilF l n 0).obj A) :
    fil0Inclusion B n (((FilF l n 0).map f).hom z) = ((AcrF l n).map f).hom (fil0Inclusion A n z) := by sorry
