-- Prove2me | solution 1 for GlobalTheory.FracAlgDedekind.exists_finite_inj_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:41.462802+00:00
-- url     : https://prove2.me/submissions/f0514653-3e33-416d-b947-f6fc952edd31

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_FracAlgDedekind_ringKrullDim_le_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FracAlgDedekind
open Order
namespace GlobalTheory.FracAlgDedekind
theorem _root_.solution (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (hB : ¬ IsField B) :
    ∃ f : Polynomial k →+* B, Function.Injective f ∧ f.Finite := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k B
  letI : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.Finite (MvPolynomial (Fin s) k) B := hfin
  have hle := ringKrullDim_le_of_isIntegral (A := MvPolynomial (Fin s) k) (R := B) hg
  have hdim : ringKrullDim (MvPolynomial (Fin s) k) = s := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  have hB1 : ringKrullDim B ≤ 1 := Ring.krullDimLE_iff.1 inferInstance
  rw [hdim] at hle
  have hs1 : s ≤ 1 := by exact_mod_cast hle.trans hB1
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : Algebra.IsIntegral k (MvPolynomial (Fin 0) k) :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId k (MvPolynomial (Fin 0) k))
        (MvPolynomial.C_surjective (Fin 0))
    have : Algebra.IsIntegral k B := Algebra.IsIntegral.trans (MvPolynomial (Fin 0) k)
    exact hB ((Algebra.IsIntegral.isField_iff_isField (algebraMap k B).injective).1
      (Field.toIsField k))
  obtain rfl : s = 1 := by omega
  let e : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
    (MvPolynomial.renameEquiv k (Equiv.equivPUnit.{1, 1} (Fin 1))).trans (MvPolynomial.pUnitAlgEquiv k)
  refine ⟨g.toRingHom.comp e.symm.toRingEquiv.toRingHom, hg.comp e.symm.injective, ?_⟩
  exact RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ e.symm.surjective)
end GlobalTheory.FracAlgDedekind
