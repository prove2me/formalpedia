-- Prove2me | Theorems.hex_24.hex_f2.Thm_GroundTheory_Automorphic_Sobolev_exists_add_eq_of_opBound
-- name    : GroundTheory.Automorphic.Sobolev.exists_add_eq_of_opBound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:20:50.643431+00:00
-- url     : https://prove2.me/theorems/24f2b384-b5e8-4314-adde-ca34f4e7b98e
-- title:
--   Sobolev: exists add eq of op Bound
-- statement:
--   The Sobolev construction uses the exists add eq of op Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocal.lean#L474-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocal.lean#L474-L499

import Mathlib
import Definitions.hex_0e.hex_02.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticOperators
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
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

theorem GroundTheory.Automorphic.Sobolev.exists_add_eq_of_opBound {K : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {s : ℝ} (hK : OpBound K s s (1 / 2))
    {z : 𝓢'(E, ℂ)} (hz : MemSobolev s 2 z) : ∃ v, MemSobolev s 2 v ∧ v + K v = z := by sorry
