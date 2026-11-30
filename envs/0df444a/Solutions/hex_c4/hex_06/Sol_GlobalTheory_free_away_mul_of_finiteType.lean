-- Prove2me | solution 1 for GlobalTheory.free_away_mul_of_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:27.5199+00:00
-- url     : https://prove2.me/submissions/b4a722ee-6d98-44f1-814c-3a9161643bde

import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeAwayMulOfFiniteType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A] [Algebra A B] [Algebra.FiniteType A B] [Algebra.IsAlgebraic A B], ∃ a : A, a ≠ 0 ∧ ∀ (c : A) (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'], IsLocalization.Away (a * c) A' → IsLocalization.Away (algebraMap A B (a * c)) B' → Module.Free A' B' := by
  intro A B _ _ _ _ _ _ _
  obtain ⟨a, ha0, hfree⟩ := (_root_.P2M_GlobalTheory_generic_freeness__a4725f454720 A).2.1 B B
  refine ⟨a, ha0, fun c A' B' _ _ _ _ _ _ _ _ hA hB => ?_⟩
  haveI := hA
  have hu : IsUnit (algebraMap A A' a) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := A') (a * c)
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  letI : Algebra (Localization.Away a) A' :=
    (IsLocalization.Away.lift a (S := Localization.Away a) hu).toAlgebra
  haveI : IsScalarTower A (Localization.Away a) A' :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (S := Localization.Away a) a hu x).symm
  haveI : Module.Free (Localization.Away a) ((Localization.Away a) ⊗[A] B) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers a) B)
  haveI : Module.Free A' (A' ⊗[A] B) :=
    Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange A
      (Localization.Away a) A' A' B)
  haveI hloc : IsLocalizedModule (Submonoid.powers (a * c))
      (IsScalarTower.toAlgHom A B B').toLinearMap := by
    rw [isLocalizedModule_iff_isLocalization, Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact hB
  have hbc := IsLocalizedModule.isBaseChange (Submonoid.powers (a * c)) A'
    (IsScalarTower.toAlgHom A B B').toLinearMap
  exact Module.Free.of_equiv hbc.equiv
end GlobalTheory
