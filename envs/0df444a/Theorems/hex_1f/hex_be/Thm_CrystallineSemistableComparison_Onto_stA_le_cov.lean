-- Prove2me | Theorems.hex_1f.hex_be.Thm_CrystallineSemistableComparison_Onto_stA_le_cov
-- name    : CrystallineSemistableComparison.Onto.stA_le_cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:20:37.545428+00:00
-- url     : https://prove2.me/theorems/1fbe087c-c1ae-55a1-9065-40922237ccbf
-- title:
--   Onto: st A le cov
-- statement:
--   The Onto construction uses the st A le cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarAbs.lean#L90-L93

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}

theorem CrystallineSemistableComparison.Onto.stA_le_cov (q : Z ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → Z.Opens) :
    StA q (Set.range U) ≤ fun T => ∃ α, inU q (U α) T := by sorry
