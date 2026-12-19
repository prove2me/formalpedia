-- Prove2me | Theorems.hex_0a.hex_50.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOf_apply
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittakerOf_apply
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-19T01:14:07.077282+00:00
-- url     : https://prove2.me/theorems/0a502ae3-2d6a-5a81-8905-54c2edd1a211
-- title:
--   Multiplicity One: whittaker Of apply
-- statement:
--   The Multiplicity One construction uses the whittaker Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L100-L101

import Mathlib
import Definitions.hex_b4.hex_91.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Functional
import Definitions.hex_71.hex_9f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ContinuousWhittakerOneRconvIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}

theorem GroundTheory.Automorphic.MultiplicityOne.whittakerOf_apply (T : cuspIntertwiners μ σ) (w : smoothSpan μ σ) :
    whittakerOf T w = whittakerAt μ σ T w := by sorry
