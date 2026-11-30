-- Prove2me | Theorems.hex_3a.hex_bb.Thm_GroundTheory_Automorphic_Sobolev_continuous_smul_of_tsupport_subset
-- name    : GroundTheory.Automorphic.Sobolev.continuous_smul_of_tsupport_subset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:35.705307+00:00
-- url     : https://prove2.me/theorems/3abb45cc-5840-43d7-9b27-20d9e2db4c1a
-- title:
--   Sobolev: continuous smul of tsupport subset
-- statement:
--   The Sobolev construction uses the continuous smul of tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L134-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L134-L147

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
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

theorem GroundTheory.Automorphic.Sobolev.continuous_smul_of_tsupport_subset {g : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hg : ContinuousOn g Ω) {φ : E → ℂ} (hφ : Continuous φ) (hφΩ : tsupport φ ⊆ Ω) :
    Continuous fun x ↦ φ x • g x := by sorry
