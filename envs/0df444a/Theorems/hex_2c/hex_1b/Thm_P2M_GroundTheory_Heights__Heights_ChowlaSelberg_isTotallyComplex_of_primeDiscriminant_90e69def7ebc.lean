-- Prove2me | Theorems.hex_2c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isTotallyComplex_of_primeDiscriminant_90e69def7ebc
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isTotallyComplex_of_primeDiscriminant_90e69def7ebc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:30.391608+00:00
-- url     : https://prove2.me/theorems/2c1bc9ab-aef9-5437-bf12-2cc88f358fc8
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg is Totally Complex of prime Discriminant 90e69def7ebc: P2 M Ground Theory Heights  Heights Chowla Selberg is Totally Complex of prime Discriminant 90
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg is Totally Complex of prime Discriminant 90e69def7ebc construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg is Totally Complex of prime Discriminant 90e69def7ebc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L14-L27

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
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
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isTotallyComplex_of_primeDiscriminant_90e69def7ebc [Algebra.IsQuadraticExtension ℚ K]
    (S : PrimeDiscriminant K) : IsTotallyComplex K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«isTotallyComplex_of_primeDiscriminant» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isTotallyComplex_of_primeDiscriminant_90e69def7ebc
