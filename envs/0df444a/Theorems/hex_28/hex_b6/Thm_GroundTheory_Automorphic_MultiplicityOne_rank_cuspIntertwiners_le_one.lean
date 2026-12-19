-- Prove2me | Theorems.hex_28.hex_b6.Thm_GroundTheory_Automorphic_MultiplicityOne_rank_cuspIntertwiners_le_one
-- name    : GroundTheory.Automorphic.MultiplicityOne.rank_cuspIntertwiners_le_one
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-19T01:14:41.784862+00:00
-- url     : https://prove2.me/theorems/28b6fc7f-7326-500a-9157-442067489f13
-- title:
--   Multiplicity One: rank cusp Intertwiners le one
-- statement:
--   The Multiplicity One construction uses the rank cusp Intertwiners le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L228-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ContinuousWhittakerOneRconvIntertwiner.lean#L228-L231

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
set_option maxHeartbeats 2000000
variable (μ σ)

theorem GroundTheory.Automorphic.MultiplicityOne.rank_cuspIntertwiners_le_one (h : Module.rank ℂ (whittakerFunctionals μ σ) ≤ 1) :
    Module.rank ℂ (cuspIntertwiners μ σ) ≤ 1 := by sorry
