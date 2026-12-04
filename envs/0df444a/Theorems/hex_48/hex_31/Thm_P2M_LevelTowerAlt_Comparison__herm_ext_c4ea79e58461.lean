-- Prove2me | Theorems.hex_48.hex_31.Thm_P2M_LevelTowerAlt_Comparison__herm_ext_c4ea79e58461
-- name    : P2M_LevelTowerAlt_Comparison__herm_ext_c4ea79e58461
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:17:24.550177+00:00
-- url     : https://prove2.me/theorems/48316eb2-dcc6-5497-af49-66fbaadb9881
-- title:
--   P2 M Level Tower Alt Comparison  herm ext c4ea79e58461: P2 M Level Tower Alt Comparison  herm ext c4ea79e58461
-- statement:
--   The P2 M Level Tower Alt Comparison  herm ext c4ea79e58461 construction uses the P2 M Level Tower Alt Comparison  herm ext c4ea79e58461 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L19-L24

import Definitions.hex_2a.hex_e4.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_55.hex_9f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenericFibreIntersectionPullback
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_01.hex_de.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoArFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top SheetDecomposition
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem P2M_LevelTowerAlt_Comparison__herm_ext_c4ea79e58461 {A B : HermLine J} (ha : A.a = B.a) (hh : A.h = B.h) : A = B := by sorry

alias «LevelTowerAlt».«Comparison₂».«herm_ext» := P2M_LevelTowerAlt_Comparison__herm_ext_c4ea79e58461
