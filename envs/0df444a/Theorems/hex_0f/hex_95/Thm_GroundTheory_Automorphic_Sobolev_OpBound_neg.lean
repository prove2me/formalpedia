-- Prove2me | Theorems.hex_0f.hex_95.Thm_GroundTheory_Automorphic_Sobolev_OpBound_neg
-- name    : GroundTheory.Automorphic.Sobolev.OpBound.neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:02:08.319205+00:00
-- url     : https://prove2.me/theorems/0f95b9c2-6438-5a32-b560-4b2c677131cf
-- title:
--   Op Bound: neg
-- statement:
--   The Op Bound construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L184-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L184-L185

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.OpBound.neg {A : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {s t C : ℝ} (h : OpBound A s t C) :
    OpBound (-A) s t C := by sorry
