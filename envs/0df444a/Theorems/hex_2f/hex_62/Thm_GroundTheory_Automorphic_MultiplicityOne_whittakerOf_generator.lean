-- Prove2me | Theorems.hex_2f.hex_62.Thm_GroundTheory_Automorphic_MultiplicityOne_whittakerOf_generator
-- name    : GroundTheory.Automorphic.MultiplicityOne.whittakerOf_generator
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-19T01:14:10.942256+00:00
-- url     : https://prove2.me/theorems/2f629df6-1e9a-55ff-8065-3fa9ca92a249
-- title:
--   Multiplicity One: whittaker Of generator
-- statement:
--   The Multiplicity One construction uses the whittaker Of generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L108-L114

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

theorem GroundTheory.Automorphic.MultiplicityOne.whittakerOf_generator (T : cuspIntertwiners μ σ) (x : normOneGL K n)
    {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ} (hf : IsSmoothTest f) (v : H) :
    whittakerOf T ⟨σ x (σ.integrated μ (UnitaryRep.ccToL1 μ f) v),
        map_mem_smoothSpan σ x (integrated_mem_smoothSpan σ hf v)⟩ =
      whittakerOne (rconv Γ₁ μ f (T.1 v)) x := by sorry
