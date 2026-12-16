-- Prove2me | Theorems.hex_3d.hex_f0.Thm_LevelTowerAlt_rt0_conj_neg_ne_zero
-- name    : LevelTowerAlt.rt0_conj_neg_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:05:42.39117+00:00
-- url     : https://prove2.me/theorems/3df09063-f633-518a-96c4-18661ea4ef5f
-- title:
--   Level Tower Alt: rt0 conj neg ne zero
-- statement:
--   The Level Tower Alt construction uses the rt0 conj neg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/Rt0ConjNegNeZero.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/Rt0ConjNegNeZero.lean#L19-L35

import Definitions.hex_02.hex_ef.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCoordLattice
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LogOmBound
import Definitions.hex_36.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FlatSat
import Definitions.hex_28.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieSignatureNumberField
import Definitions.hex_bb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyUniformisationStatement
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatTheoremOfResolutionGagaStatement
import Definitions.hex_8e.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KroneckerCharacterPeriodFormulaStatement
import Definitions.hex_7a.hex_eb.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemSpan
import Definitions.hex_97.hex_9f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_Rt0ConjNegNeZero
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_EigRank_rt0_conj_neg_ne_zero
import Theorems.hex_22.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FlatFirstTheorem_rt0_conj_neg_ne_zero
import Theorems.hex_1c.hex_6e.Thm_GlobalTheory_CurveEndo_rt0_conj_neg_ne_zero
import Theorems.hex_46.hex_90.Thm_GlobalTheory_ModelsExist_rt0_conj_neg_ne_zero
import Theorems.hex_b7.hex_17.Thm_UpperTheory_Reformulated_B_ComplexConjugateRootEqNeg_rt0_conj_neg_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GroundTheory.Heights₂.Heights
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem LevelTowerAlt.rt0_conj_neg_ne_zero (H : Host E) : starRingEnd ℂ H.rt0 = -H.rt0 ∧ H.rt0 ≠ 0 := by sorry
