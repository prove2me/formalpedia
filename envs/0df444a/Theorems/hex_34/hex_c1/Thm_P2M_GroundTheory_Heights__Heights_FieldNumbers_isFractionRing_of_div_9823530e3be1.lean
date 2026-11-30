-- Prove2me | Theorems.hex_34.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isFractionRing_of_div_9823530e3be1
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_isFractionRing_of_div_9823530e3be1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T07:53:52.318163+00:00
-- url     : https://prove2.me/theorems/34c1b72b-3456-5215-a005-64eb60b1ddd9
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers is Fraction Ring of div 9823530e3be1: P2 M Ground Theory Heights  Heights Field Numbers is Fraction Ring of div 9823530e3be1
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers is Fraction Ring of div 9823530e3be1 construction uses the P2 M Ground Theory Heights  Heights Field Numbers is Fraction Ring of div 9823530e3be1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PSemilocalFiniteRank.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PSemilocalFiniteRank.lean#L19-L23

import Mathlib
import Definitions.hex_30.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsFibreFinite
import Definitions.hex_6d.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalFinite
import Definitions.hex_78.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegZeroLocFrac
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u
variable {F L₀ L : Type*} [Field F] [Field L₀] [Field L] [Algebra F L₀] [Algebra F L]

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_isFractionRing_of_div_9823530e3be1 {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    (inj : Function.Injective (algebraMap A K))
    (surj : ∀ z : K, ∃ x y : A, z = algebraMap A K x / algebraMap A K y) : IsFractionRing A K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«isFractionRing_of_div» := P2M_GroundTheory_Heights__Heights_FieldNumbers_isFractionRing_of_div_9823530e3be1
