-- Prove2me | solution 1 for UpperTheory.integralClosure_finite_of_finiteType_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:45.59828+00:00
-- url     : https://prove2.me/submissions/e6dcc26a-f5db-4fc6-93ea-758e3f1085a3

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
import Definitions.hex_3c.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_NoetherReduction
import Definitions.hex_1d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_NoetherCharP
import Definitions.hex_11.hex_a7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IntegralClosureFiniteOfFiniteTypeDomain
import Theorems.hex_fc.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_finite_integralClosure_mvPolynomial_of_charP_2951564eb6bc
import Theorems.hex_b6.hex_30.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_finite_integralClosure_mvPolynomial_of_charZero_f3c1cd062f3c
import Theorems.hex_fc.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_finite_integralClosure_of_forall_mvPolynomial_4e8918a7d574


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open scoped IntermediateField.algebraAdjoinAdjoin
namespace UpperTheory
theorem _root_.solution :
    LateralTheory.E.LeafIntClosureAlgPf.LeafIntClFinite := by
  intro Ω L _ _ _ u _ hfd
  have : Algebra.FiniteType Ω (Algebra.adjoin Ω {u}) :=
    .adjoin_of_finite (Set.finite_singleton u)
  refine GroundTheory.Heights₂.Heights.FieldNumbers.finite_integralClosure_of_forall_mvPolynomial
    Ω (Algebra.adjoin Ω {u}) (IntermediateField.adjoin Ω {u}) L ?_
  intro s L' _ _ _ _ _
  obtain ⟨p, hp⟩ := CharP.exists Ω
  rcases CharP.char_is_prime_or_zero Ω p with hpr | rfl
  · haveI : Fact p.Prime := ⟨hpr⟩
    exact GroundTheory.Heights₂.Heights.FieldNumbers.finite_integralClosure_mvPolynomial_of_charP Ω p s L'
  · haveI : CharZero Ω := CharP.charP_to_charZero Ω
    exact GroundTheory.Heights₂.Heights.FieldNumbers.finite_integralClosure_mvPolynomial_of_charZero Ω s L'
end UpperTheory
