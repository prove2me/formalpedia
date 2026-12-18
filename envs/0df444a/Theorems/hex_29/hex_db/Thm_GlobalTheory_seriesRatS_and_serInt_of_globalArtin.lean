-- Prove2me | Theorems.hex_29.hex_db.Thm_GlobalTheory_seriesRatS_and_serInt_of_globalArtin
-- name    : GlobalTheory.seriesRatS_and_serInt_of_globalArtin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:58:41.020397+00:00
-- url     : https://prove2.me/theorems/29db17cb-6fd2-559e-ac2d-1826524555fb
-- title:
--   Global Theory: series Rat S and ser Int of global Artin
-- statement:
--   The Global Theory construction uses the series Rat S and ser Int of global Artin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesRationalIntegral.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesRationalIntegral.lean#L12-L15

import Mathlib
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UntwistedThetaRationalOnGoodCoversStatement
import Definitions.hex_1a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesRationalOnGoodCoversOfUntwistedStatement
import Definitions.hex_b1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesIntegralUniformPrimePowerStatement
import Definitions.hex_3e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesRationalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.seriesRatS_and_serInt_of_globalArtin :
    GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.SerStd.SeriesRatS ∧ GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.SerInt := by sorry
