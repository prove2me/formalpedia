-- Prove2me | Theorems.hex_43.hex_11.Thm_GroundTheory_Global_Elliptic_eq_of_eventuallyEq_codiscrete
-- name    : GroundTheory.Global.Elliptic.eq_of_eventuallyEq_codiscrete
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:45:23.853149+00:00
-- url     : https://prove2.me/theorems/4311701f-c906-5a0d-9805-e7313524dc7b
-- title:
--   Elliptic: eq of eventually Eq codiscrete
-- statement:
--   The Elliptic construction uses the eq of eventually Eq codiscrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L310-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L310-L317

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}

theorem GroundTheory.Global.Elliptic.eq_of_eventuallyEq_codiscrete {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[codiscrete ℂ] f₂)
    (h₁ : ContinuousAt f₁ z) (h₂ : ContinuousAt f₂ z) : f₁ z = f₂ z := by sorry
