-- Prove2me | solution 1 for GlobalTheory.T.archimedeanThetaCorrespondence_towers_real_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:26:49.611085+00:00
-- url     : https://prove2.me/submissions/548b76c8-559d-44dc-b995-734623c31848

import Mathlib
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanThetaCorrespondenceTowersRealData
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_76.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanThetaCorrespondenceTowersRealDataStatement
import Theorems.hex_1d.hex_7a.Thm_GlobalTheory_TwArch_archOnRecord_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ArchOnRecord D := by
  first | exact @GlobalTheory.TwArch.archOnRecord_closed | exact GlobalTheory.TwArch.archOnRecord_closed | (intros; apply GlobalTheory.TwArch.archOnRecord_closed <;> assumption)
end _root_.GlobalTheory.T
