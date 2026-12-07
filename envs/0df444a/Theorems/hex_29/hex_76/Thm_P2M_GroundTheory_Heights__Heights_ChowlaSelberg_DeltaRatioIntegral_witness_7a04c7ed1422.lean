-- Prove2me | Theorems.hex_29.hex_76.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_DeltaRatioIntegral_witness_7a04c7ed1422
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_DeltaRatioIntegral_witness_7a04c7ed1422
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:00.988675+00:00
-- url     : https://prove2.me/theorems/2976a13e-59b6-5520-b27e-1d336e48ce2d
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Delta Ratio Integral witness 7a04c7ed1422: P2 M Ground Theory Heights  Heights Chowla Selberg Delta Ratio Integral witness 7a04c7ed1422
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Delta Ratio Integral witness 7a04c7ed1422 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Delta Ratio Integral witness 7a04c7ed1422 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsWitness.lean#L141-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsWitness.lean#L141-L156

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness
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
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic GroundTheory.Arith.Abelian Module IntermediateField
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_DeltaRatioIntegral_witness_7a04c7ed1422 :
    ∃ (L L' : PeriodPair) (p : ℕ), p.Prime ∧ L.lattice ≤ L'.lattice ∧
      L.lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup = p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«DeltaRatioIntegral».«witness» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_DeltaRatioIntegral_witness_7a04c7ed1422
