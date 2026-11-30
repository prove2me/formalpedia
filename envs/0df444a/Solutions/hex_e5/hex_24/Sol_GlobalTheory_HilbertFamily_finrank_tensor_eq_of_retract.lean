-- Prove2me | solution 1 for GlobalTheory.HilbertFamily.finrank_tensor_eq_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:42:30.633997+00:00
-- url     : https://prove2.me/submissions/4becc04f-ae43-4050-aa17-4e4bb2d39ac7

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.HilbertFamily
open MvPolynomial
namespace GlobalTheory.HilbertFamily
theorem _root_.solution {A M N : Type} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A N]
    (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hri : r ∘ₗ i = LinearMap.id) (a : A)
    (ha : ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      Module.Free B (B ⊗[A] M))
    (K : Type) [Field K] [Algebra A K] (hK : algebraMap A K a ≠ 0) :
    Module.finrank K (K ⊗[A] N) =
      Module.finrank (FractionRing A) (FractionRing A ⊗[A] N) := by
  let p : Ideal A := RingHom.ker (algebraMap A K)
  haveI : p.IsPrime := RingHom.ker_isPrime _
  let B := Localization.AtPrime p
  haveI : Module.Free B (B ⊗[A] M) :=
    ha B (IsLocalization.map_units B (⟨a, hK⟩ : p.primeCompl))
  haveI : Module.Flat B (B ⊗[A] N) :=
    Module.Flat.of_retract (i.baseChange B) (r.baseChange B) (by
      rw [← LinearMap.baseChange_comp, hri, LinearMap.baseChange_id])
  haveI : Module.Free B (B ⊗[A] N) := Module.free_of_flat_of_isLocalRing
  have key : ∀ (L : Type) [Field L] [Algebra A L],
      (∀ y : p.primeCompl, IsUnit (algebraMap A L y)) →
      Module.finrank L (L ⊗[A] N) = Module.finrank B (B ⊗[A] N) := by
    intro L _ _ hL
    letI : Algebra B L := (IsLocalization.lift (M := p.primeCompl) hL).toAlgebra
    haveI : IsScalarTower A B L :=
      .of_algebraMap_eq fun y => (IsLocalization.lift_eq (M := p.primeCompl) hL y).symm
    rw [← Module.finrank_baseChange (R := L) (S := B) (M' := B ⊗[A] N)]
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange A B L L N).finrank_eq.symm
  rw [key K fun y => isUnit_iff_ne_zero.2 y.2, key (FractionRing A) fun y => ?_]
  refine isUnit_iff_ne_zero.2 ?_
  rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  intro h
  exact y.2 (h ▸ p.zero_mem)
end GlobalTheory.HilbertFamily
