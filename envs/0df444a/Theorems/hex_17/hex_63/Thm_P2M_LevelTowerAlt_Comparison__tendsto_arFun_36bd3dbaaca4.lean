-- Prove2me | Theorems.hex_17.hex_63.Thm_P2M_LevelTowerAlt_Comparison__tendsto_arFun_36bd3dbaaca4
-- name    : P2M_LevelTowerAlt_Comparison__tendsto_arFun_36bd3dbaaca4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:16:23.625512+00:00
-- url     : https://prove2.me/theorems/1763176e-8943-5445-a059-53ae40bc4090
-- title:
--   P2 M Level Tower Alt Comparison  tendsto ar Fun 36bd3dbaaca4: P2 M Level Tower Alt Comparison  tendsto ar Fun 36bd3dbaaca4
-- statement:
--   The P2 M Level Tower Alt Comparison  tendsto ar Fun 36bd3dbaaca4 construction uses the P2 M Level Tower Alt Comparison  tendsto ar Fun 36bd3dbaaca4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L120-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L120-L129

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
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
variable (M : RootModel Ψ N) {II : IntersectionSystem}

theorem P2M_LevelTowerAlt_Comparison__tendsto_arFun_36bd3dbaaca4 (h : M.Converges II) (F : RPA Ψ N) :
    Tendsto (fun t => M.arFun II t F) (𝓝[>] 0) (𝓝 (M.PP II F)) := by sorry

alias «LevelTowerAlt».«Comparison₂».«tendsto_arFun» := P2M_LevelTowerAlt_Comparison__tendsto_arFun_36bd3dbaaca4
