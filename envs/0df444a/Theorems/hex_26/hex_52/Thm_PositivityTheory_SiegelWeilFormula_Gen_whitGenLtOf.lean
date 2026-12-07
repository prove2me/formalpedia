-- Prove2me | Theorems.hex_26.hex_52.Thm_PositivityTheory_SiegelWeilFormula_Gen_whitGenLtOf
-- name    : PositivityTheory.SiegelWeilFormula.Gen.whitGenLtOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:05:22.045198+00:00
-- url     : https://prove2.me/theorems/2652cd70-a22c-550b-ba4a-f8b5002a9342
-- title:
--   Gen: whit Gen Lt Of
-- statement:
--   The Gen construction uses the whit Gen Lt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/WXMain.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/WXMain.lean#L135-L138

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
import Definitions.hex_06.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SiegelDensitiesLowAOf
import Definitions.hex_54.hex_1d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_WXMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section

theorem PositivityTheory.SiegelWeilFormula.Gen.whitGenLtOf : PositivityTheory.SiegelWeilFormula.Gen.LocFin2 → PositivityTheory.SiegelWeilFormula.Gen.UnrWhit →
    PositivityTheory.SiegelWeilFormula.Gen.RealWhit → PositivityTheory.SiegelWeilFormula.Gen.FactorX → PositivityTheory.PfSWUS.HMass.SiegelDensitiesLowA →
    PositivityTheory.SiegelWeilFormula.Gen.WhitGenLt := by sorry
