-- Prove2me | Theorems.hex_1d.hex_7a.Thm_GlobalTheory_TwArch_archOnRecord_closed
-- name    : GlobalTheory.TwArch.archOnRecord_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:36:13.355491+00:00
-- url     : https://prove2.me/theorems/1d7a3e86-8515-53c1-b8c5-5a06d53b3e36
-- title:
--   Tw Arch: arch On Record closed
-- statement:
--   The Tw Arch construction uses the arch On Record closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ArchimedeanThetaCorrespondenceTowersRealData.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ArchimedeanThetaCorrespondenceTowersRealData.lean#L10-L12

import Mathlib
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_bc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesHarishChandraModuleAdmissible
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanThetaCorrespondenceTowersRealData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.TwArch

theorem GlobalTheory.TwArch.archOnRecord_closed : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules →
    ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ArchOnRecord D := by sorry
