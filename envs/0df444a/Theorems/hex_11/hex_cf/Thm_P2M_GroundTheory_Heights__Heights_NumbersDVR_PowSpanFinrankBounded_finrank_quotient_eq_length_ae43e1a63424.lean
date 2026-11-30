-- Prove2me | Theorems.hex_11.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_finrank_quotient_eq_length_ae43e1a63424
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_finrank_quotient_eq_length_ae43e1a63424
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:59.402417+00:00
-- url     : https://prove2.me/theorems/11cfa6d8-bbfb-592d-9e2c-5adcba9121cc
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded finrank quotient eq length ae43e1a63424: P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded finrank quoti
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded finrank quotient eq length ae43e1a63424 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded finrank quotient eq length ae43e1a63424 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPowSpanFinrankBounded.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPowSpanFinrankBounded.lean#L20-L28

import Mathlib
import Definitions.hex_b6.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KrullDimQuotientEqOneIffEqBot
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_ea.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPowSpanFinrankBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open IsLocalRing Module
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_finrank_quotient_eq_length_ae43e1a63424 {A : Type u} [CommRing A] [IsLocalRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (finrank (A ⧸ maximalIdeal A) (M ⧸ maximalIdeal A • (⊤ : Submodule A M)) : ℕ∞) =
      length A (M ⧸ maximalIdeal A • (⊤ : Submodule A M)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PowSpanFinrankBounded».«finrank_quotient_eq_length» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_finrank_quotient_eq_length_ae43e1a63424
