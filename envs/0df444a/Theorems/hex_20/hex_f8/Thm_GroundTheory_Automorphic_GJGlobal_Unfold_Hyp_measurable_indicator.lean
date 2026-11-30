-- Prove2me | Theorems.hex_20.hex_f8.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_measurable_indicator
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.measurable_indicator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:23.031426+00:00
-- url     : https://prove2.me/theorems/20f822f8-0b87-5e5e-9519-aeea9dba738e
-- title:
--   Hyp: measurable indicator
-- statement:
--   The Hyp construction uses the measurable indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L112-L114

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.measurable_indicator (h : Hyp ν u L D Λ E S) (q g : G) :
    Measurable (fun Z : V => E.indicator (1 : G → ℝ≥0∞) (q * u Z * g)) := by sorry
