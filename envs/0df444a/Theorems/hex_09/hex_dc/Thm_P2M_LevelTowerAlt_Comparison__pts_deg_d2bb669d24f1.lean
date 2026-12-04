-- Prove2me | Theorems.hex_09.hex_dc.Thm_P2M_LevelTowerAlt_Comparison__pts_deg_d2bb669d24f1
-- name    : P2M_LevelTowerAlt_Comparison__pts_deg_d2bb669d24f1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:16:15.990965+00:00
-- url     : https://prove2.me/theorems/09dcf8a1-4811-5525-a5ca-bc585fe47cc0
-- title:
--   P2 M Level Tower Alt Comparison  pts deg d2bb669d24f1: P2 M Level Tower Alt Comparison  pts deg d2bb669d24f1
-- statement:
--   The P2 M Level Tower Alt Comparison  pts deg d2bb669d24f1 construction uses the P2 M Level Tower Alt Comparison  pts deg d2bb669d24f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean#L34-L41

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

theorem P2M_LevelTowerAlt_Comparison__pts_deg_d2bb669d24f1 (hI : PB.Inputs) {P : Ideal (MRing J)} {e : ℕ} (hP : IsArithVar P (e + 1)) {L L' : Fin e → HermLine J}
    (hL : ∀ j, IsSmoothHerm (L j)) (hL' : ∀ j, IsSmoothHerm (L' j)) (h : ∀ j, (L j).a = (L' j).a) :
    ptsIntegral (e := e) P (fun i z => Real.log ((L i).h z)) (fun _ => 1) =
      ptsIntegral (e := e) P (fun i z => Real.log ((L' i).h z)) (fun _ => 1) := by sorry

alias «LevelTowerAlt».«Comparison₂».«pts_deg» := P2M_LevelTowerAlt_Comparison__pts_deg_d2bb669d24f1
