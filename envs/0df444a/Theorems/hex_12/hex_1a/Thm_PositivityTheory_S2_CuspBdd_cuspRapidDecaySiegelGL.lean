-- Prove2me | Theorems.hex_12.hex_1a.Thm_PositivityTheory_S2_CuspBdd_cuspRapidDecaySiegelGL
-- name    : PositivityTheory.S2.CuspBdd.cuspRapidDecaySiegelGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:22:34.411165+00:00
-- url     : https://prove2.me/theorems/121a43c3-0db4-57f6-abcf-c398daeca526
-- title:
--   Cusp Bdd: cusp Rapid Decay Siegel GL
-- statement:
--   The Cusp Bdd construction uses the cusp Rapid Decay Siegel GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/CuspRapidDecayGL/CuspRapidDecaySiegelGL.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/CuspRapidDecayGL/CuspRapidDecaySiegelGL.lean#L15-L20

import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
import Definitions.hex_5d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidDecayOfOneParabolicBounds
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_07.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAddHaarMeasureUnipMeasure
import Definitions.hex_0f.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGrowthUniform
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.S2 PositivityTheory.S2.CuspBdd

theorem PositivityTheory.S2.CuspBdd.cuspRapidDecaySiegelGL : GlobalTheory.Published.CuspRapidDecaySiegelGL := by sorry
