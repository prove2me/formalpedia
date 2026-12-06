-- Prove2me | Theorems.hex_23.hex_99.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_bot_univ
-- name    : PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.fd_bot_univ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:46.640352+00:00
-- url     : https://prove2.me/theorems/2399c038-ab23-5e18-afdf-8ebadd45d612
-- title:
--   Coord K: fd bot univ
-- statement:
--   The Coord K construction uses the fd bot univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/VaddInvBotProd.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/VaddInvBotProd.lean#L10-L14

import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK

theorem PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.fd_bot_univ {X : Type} [AddGroup X] [MeasurableSpace X] (μ : Measure X) :
    IsAddFundamentalDomain (⊥ : AddSubgroup X) Set.univ μ := by sorry
