-- Prove2me | Theorems.hex_43.hex_75.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_flag_eq_span_ce248ad504cb
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_flag_eq_span_ce248ad504cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:07.400739+00:00
-- url     : https://prove2.me/theorems/4375fd2b-c334-5e2a-b102-c25dfb46c6e5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag flag eq span ce248ad504cb: P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Fl
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag flag eq span ce248ad504cb construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Flag Frame Of Full Flag flag eq span ce248ad504cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFrameOfFullFlag.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFrameOfFullFlag.lean#L14-L35

import Mathlib
import Definitions.hex_1a.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisMore
import Definitions.hex_5b.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFrameOfFullFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.FlagFrameOfFullFlag

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_flag_eq_span_ce248ad504cb {Ω : Type*} [Field Ω] {E : Type*} [AddCommGroup E] [Module Ω E]
    [FiniteDimensional Ω E] {N : ℕ} (Vs : Fin (N + 1) → Submodule Ω E) (mono : Monotone Vs)
    (dim : ∀ i, Module.finrank Ω (Vs i) = (i : ℕ)) (b : Fin N → E) (hb : LinearIndependent Ω b)
    (hmem : ∀ q, b q ∈ Vs q.succ) (j : Fin (N + 1)) :
    Vs j = Submodule.span Ω (b '' {q | (q : ℕ) < j}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BundleExamples».«FlagFrameOfFullFlag».«flag_eq_span» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_FlagFrameOfFullFlag_flag_eq_span_ce248ad504cb
