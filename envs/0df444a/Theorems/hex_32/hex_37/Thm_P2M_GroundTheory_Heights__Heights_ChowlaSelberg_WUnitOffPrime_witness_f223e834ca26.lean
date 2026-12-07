-- Prove2me | Theorems.hex_32.hex_37.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_witness_f223e834ca26
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_witness_f223e834ca26
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:46.445588+00:00
-- url     : https://prove2.me/theorems/3237dc4f-e4e9-5348-a221-7874d4220af4
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime witness f223e834ca26: P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime witness f223e834ca26
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime witness f223e834ca26 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg WUnit Off Prime witness f223e834ca26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsWitness.lean#L180-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsWitness.lean#L180-L186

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_witness_f223e834ca26 :
    ∃ (σ : cyclo3 →+* ℂ) (L : PeriodPair) (𝔭 : (Ideal (𝓞 cyclo3))⁰),
      latticeEnd L = cmRing σ ∧ (𝔭 : Ideal (𝓞 cyclo3)).IsPrime ∧
        (Ideal.absNorm (𝔭 : Ideal (𝓞 cyclo3))).Prime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«WUnitOffPrime».«witness» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_witness_f223e834ca26
