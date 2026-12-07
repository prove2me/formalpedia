-- Prove2me | Theorems.hex_14.hex_28.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_eq_or_eq_conjugate_1a48ac6b3015
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_eq_or_eq_conjugate_1a48ac6b3015
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:57.466376+00:00
-- url     : https://prove2.me/theorems/1428a9ee-fa4e-5a80-8c95-b85e9e8e2e36
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant eq or eq conjugate 1a48ac6b3015: P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant eq or eq conjugate 1a48ac6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant eq or eq conjugate 1a48ac6b3015 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Prime Discriminant eq or eq conjugate 1a48ac6b3015 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PeriodLatticeIdeal.lean#L34-L44

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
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
open NumberField Module GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian WeierstrassCurve
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_eq_or_eq_conjugate_1a48ac6b3015 (S : PrimeDiscriminant K) (σ τ : K →+* ℂ) :
    τ = σ ∨ τ = ComplexEmbedding.conjugate σ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«PrimeDiscriminant».«eq_or_eq_conjugate» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_eq_or_eq_conjugate_1a48ac6b3015
