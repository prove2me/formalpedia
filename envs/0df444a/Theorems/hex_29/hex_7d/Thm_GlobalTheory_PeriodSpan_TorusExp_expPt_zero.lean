-- Prove2me | Theorems.hex_29.hex_7d.Thm_GlobalTheory_PeriodSpan_TorusExp_expPt_zero
-- name    : GlobalTheory.PeriodSpan.TorusExp.expPt_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:07:11.498484+00:00
-- url     : https://prove2.me/theorems/297d83e0-89b7-534a-b989-5b38d34c55c0
-- title:
--   Torus Exp: exp Pt zero
-- statement:
--   The Torus Exp construction uses the exp Pt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusPointsSubsetHolPeriodicOneParamSpan.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusPointsSubsetHolPeriodicOneParamSpan.lean#L48-L51

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_45.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPerHolOne
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorusPointsSubsetHolPeriodicOneParamSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.PeriodSpan GlobalTheory.PeriodSpan.TorusExp
variable {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.PeriodSpan.TorusExp.expPt_zero : expPt (0 : Λ →+ ℂ) = 1 := by sorry
