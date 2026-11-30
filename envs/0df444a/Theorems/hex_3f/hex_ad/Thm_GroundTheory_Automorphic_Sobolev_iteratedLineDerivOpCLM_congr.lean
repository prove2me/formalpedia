-- Prove2me | Theorems.hex_3f.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_iteratedLineDerivOpCLM_congr
-- name    : GroundTheory.Automorphic.Sobolev.iteratedLineDerivOpCLM_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:23.066512+00:00
-- url     : https://prove2.me/theorems/3fad6048-918d-59b6-8491-cc6a3ce54992
-- title:
--   Sobolev: iterated Line Deriv Op CLM congr
-- statement:
--   The Sobolev construction uses the iterated Line Deriv Op CLM congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L31-L33

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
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

theorem GroundTheory.Automorphic.Sobolev.iteratedLineDerivOpCLM_congr {k k' : ℕ} (h : k = k') (w : Fin k' → E) :
    iteratedLineDerivOpCLM ℂ 𝓢'(E, ℂ) (w ∘ Fin.cast h) = iteratedLineDerivOpCLM ℂ 𝓢'(E, ℂ) w := by sorry
