-- Prove2me | Theorems.hex_05.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_eq_spanSingleton_mul_inv_2f567e51cd76
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_eq_spanSingleton_mul_inv_2f567e51cd76
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:54.845091+00:00
-- url     : https://prove2.me/theorems/050e75f0-1b36-5dbd-a448-53cf5bccc964
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg exists eq span Singleton mul inv 2f567e51cd76: P2 M Ground Theory Heights  Heights Chowla Selberg exists eq span Singleton mul inv 2f567e51cd76
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg exists eq span Singleton mul inv 2f567e51cd76 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg exists eq span Singleton mul inv 2f567e51cd76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L48-L64

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
omit [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_eq_spanSingleton_mul_inv_2f567e51cd76 (𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (x : K) (𝔞 : (Ideal (𝓞 K))⁰), (𝔟 : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ x * ↑(FractionalIdeal.mk0 K 𝔞)⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«exists_eq_spanSingleton_mul_inv» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_eq_spanSingleton_mul_inv_2f567e51cd76
