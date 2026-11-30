-- Prove2me | solution 1 for GlobalTheory.finite_quotient_of_finiteType_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:30:56.152899+00:00
-- url     : https://prove2.me/submissions/847eb7ed-ff39-4c0c-8298-25b411c1dd0d

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_a3.hex_ac.Thm_ReciprocityTheory_AnForm_R_IntegerToRational_isJacobsonRing_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
namespace GlobalTheory
theorem _root_.solution {A : Type*} [CommRing A] [Algebra.FiniteType ℤ A]
    (m : Ideal A) [m.IsMaximal] : Finite (A ⧸ m) := by
  letI := Ideal.Quotient.field m
  haveI := ReciprocityTheory.AnForm.R.IntegerToRational.isJacobsonRing_int
  haveI : Module.Finite ℤ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ _
  obtain ⟨p, hp⟩ := CharP.exists (A ⧸ m)
  have hp0 : p ≠ 0 := by
    rintro rfl
    haveI := CharP.charP_to_charZero (A ⧸ m)
    exact Int.not_isField (isField_of_isIntegral_of_isField
      (algebraMap ℤ (A ⧸ m)).injective_int (Field.toIsField _))
  haveI : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero (A ⧸ m) p).resolve_right hp0⟩
  letI := ZMod.algebra (A ⧸ m) p
  haveI : Module.Finite (ZMod p) (A ⧸ m) := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod p)
end GlobalTheory
