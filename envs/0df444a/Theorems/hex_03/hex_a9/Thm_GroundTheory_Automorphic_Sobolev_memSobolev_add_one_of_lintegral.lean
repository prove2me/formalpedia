-- Prove2me | Theorems.hex_03.hex_a9.Thm_GroundTheory_Automorphic_Sobolev_memSobolev_add_one_of_lintegral
-- name    : GroundTheory.Automorphic.Sobolev.memSobolev_add_one_of_lintegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T00:46:09.015109+00:00
-- url     : https://prove2.me/theorems/03a9ab4f-ebf8-4606-b27c-608cb1174f2a
-- title:
--   Sobolev: mem Sobolev add one of lintegral
-- statement:
--   The Sobolev construction uses the mem Sobolev add one of lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevFriedrichs.lean#L103-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/SobolevFriedrichs.lean#L103-L144

import Mathlib
import Definitions.hex_49.hex_f5.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevMollifier
import Definitions.hex_0f.hex_f9.Def_GroundTheory_AutomorphicForms_PartialDifferential_SobolevFriedrichs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem GroundTheory.Automorphic.Sobolev.memSobolev_add_one_of_lintegral {s : ℝ} (u : SobolevSpace E F s)
    (h : ∀ v : E, ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * inner ℝ ξ v ^ 2 *
      ‖fourierFun u ξ‖ ^ 2) < ⊤) :
    MemSobolev (s + 1) 2 (SobolevSpace.toDistribution u) := by sorry
