-- Prove2me | Theorems.hex_10.hex_f1.Thm_P2M_LevelTowerAlt_Comparison__arFun_word_6a39c1897072
-- name    : P2M_LevelTowerAlt_Comparison__arFun_word_6a39c1897072
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:16:21.637912+00:00
-- url     : https://prove2.me/theorems/10f17773-1dc0-5d74-998c-205b94d1e51a
-- title:
--   P2 M Level Tower Alt Comparison  ar Fun word 6a39c1897072: P2 M Level Tower Alt Comparison  ar Fun word 6a39c1897072
-- statement:
--   The P2 M Level Tower Alt Comparison  ar Fun word 6a39c1897072 construction uses the P2 M Level Tower Alt Comparison  ar Fun word 6a39c1897072 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L81-L94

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

theorem P2M_LevelTowerAlt_Comparison__arFun_word_6a39c1897072 (hII : IsFullIntersectionSystem II) (t : ℝ) (w : Fin (dimFl Ψ N + 1) → Ψ × Fin N) :
    M.arFun II t (toA (∏ j, X (w j))) * M.δ = II M.K M.ι M.P (dimFl Ψ N + 1) fun j => M.x t (w j) := by sorry

alias «LevelTowerAlt».«Comparison₂».«arFun_word» := P2M_LevelTowerAlt_Comparison__arFun_word_6a39c1897072
