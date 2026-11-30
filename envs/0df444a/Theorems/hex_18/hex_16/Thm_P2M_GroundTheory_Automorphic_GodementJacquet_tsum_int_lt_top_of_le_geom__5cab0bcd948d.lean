-- Prove2me | Theorems.hex_18.hex_16.Thm_P2M_GroundTheory_Automorphic_GodementJacquet_tsum_int_lt_top_of_le_geom__5cab0bcd948d
-- name    : P2M_GroundTheory_Automorphic_GodementJacquet_tsum_int_lt_top_of_le_geom__5cab0bcd948d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:51.870324+00:00
-- url     : https://prove2.me/theorems/1816a1f9-beef-50dc-a4f8-0f49998c2da3
-- title:
--   P2 M Ground Theory Automorphic Godement Jacquet tsum int lt top of le geom  5cab0bcd948d: P2 M Ground Theory Automorphic Godement Jacquet tsum int lt top of le geom  5cab0bcd948d
-- statement:
--   The P2 M Ground Theory Automorphic Godement Jacquet tsum int lt top of le geom  5cab0bcd948d construction uses the P2 M Ground Theory Automorphic Godement Jacquet tsum int lt top of le geom  5cab0bcd948d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L107-L120

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal

theorem P2M_GroundTheory_Automorphic_GodementJacquet_tsum_int_lt_top_of_le_geom__5cab0bcd948d {a : ℤ → ℝ≥0∞} {M r₁ r₂ : ℝ≥0∞} (hM : M ≠ ∞) (hr₁ : r₁ < 1)
    (hr₂ : r₂ < 1) (h₁ : ∀ k : ℕ, a k ≤ M * r₁ ^ k) (h₂ : ∀ k : ℕ, a (-(k + 1 : ℤ)) ≤ M * r₂ ^ k) :
    ∑' j, a j < ∞ := by sorry

alias «GroundTheory».«Automorphic».«GodementJacquet».«tsum_int_lt_top_of_le_geom₂» := P2M_GroundTheory_Automorphic_GodementJacquet_tsum_int_lt_top_of_le_geom__5cab0bcd948d
