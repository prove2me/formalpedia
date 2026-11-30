-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_ToricBlock_iff_bundle_3e06c6c01f42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:22.491131+00:00
-- url     : https://prove2.me/submissions/4ffaadf2-489b-4c9f-9a1a-dcceb3aad748

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.ToricBlock
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.ToricBlock
theorem _root_.solution {n a g m k : ℕ} (E : PeriodChartData n a g m k) (r : ℕ) :
    ToricBlock E r ↔ ∃ T : GroundTheory.Heights₂.Heights.ToricBlock E.bundle, T.r = r :=
  ⟨fun h => ⟨toBundled (D := E.bundle) h, rfl⟩, by rintro ⟨T, rfl⟩; exact ofBundled T⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.ToricBlock
