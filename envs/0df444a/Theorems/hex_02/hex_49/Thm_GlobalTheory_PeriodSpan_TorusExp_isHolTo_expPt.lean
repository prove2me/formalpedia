-- Prove2me | Theorems.hex_02.hex_49.Thm_GlobalTheory_PeriodSpan_TorusExp_isHolTo_expPt
-- name    : GlobalTheory.PeriodSpan.TorusExp.isHolTo_expPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:35:29.927858+00:00
-- url     : https://prove2.me/theorems/0249f63c-7e6f-5c3f-88d9-7ea8fac92e2c
-- title:
--   Torus Exp: is Hol To exp Pt
-- statement:
--   The Torus Exp construction uses the is Hol To exp Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusPointsSubsetHolPeriodicOneParamSpan.lean#L96-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorusPointsSubsetHolPeriodicOneParamSpan.lean#L96-L139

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

theorem GlobalTheory.PeriodSpan.TorusExp.isHolTo_expPt {m : ℂ → Λ →+ ℂ} (hm : ∀ x, Differentiable ℂ fun s => m s x) :
    IsHolTo Set.univ fun s => (show Sp ℂ ⟶ _ from (expPt (m s)).left) := by sorry
