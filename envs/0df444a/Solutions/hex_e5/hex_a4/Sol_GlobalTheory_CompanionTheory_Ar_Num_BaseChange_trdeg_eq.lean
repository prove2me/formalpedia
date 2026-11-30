-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.trdeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:51.3861+00:00
-- url     : https://prove2.me/submissions/0326a314-fa08-46b1-959f-3e0247cf8c79

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution {σ O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
    [Algebra.IsAlgebraic O O'] (hinj : Function.Injective (algebraMap O O'))
    {P : Ideal (MvPolynomial σ O)} {P' : Ideal (MvPolynomial σ O')} [P.IsPrime] [P'.IsPrime]
    (hc : P'.comap (MvPolynomial.map (algebraMap O O')) = P)
    (hC : P.comap (C : O →+* MvPolynomial σ O) = ⊥)
    (hC' : P'.comap (C : O' →+* MvPolynomial σ O') = ⊥) :
    Algebra.trdeg O' (MvPolynomial σ O' ⧸ P') = Algebra.trdeg O (MvPolynomial σ O ⧸ P) := by
  let φ : (MvPolynomial σ O ⧸ P) →+* (MvPolynomial σ O' ⧸ P') :=
    Ideal.quotientMap P' (MvPolynomial.map (algebraMap O O')) hc.ge
  have hφ : Function.Injective φ := Ideal.quotientMap_injective' hc.le
  let _ : Algebra (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P') := φ.toAlgebra
  have hφa : ∀ t, algebraMap (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P') (Ideal.Quotient.mk P t) =
      Ideal.Quotient.mk P' (MvPolynomial.map (algebraMap O O') t) := fun t => Ideal.quotientMap_mk
  have : IsScalarTower O (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P') :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change _ = algebraMap (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P')
        (Ideal.Quotient.mk P (C a))
      rw [hφa, map_C]
      rfl
  have : IsScalarTower O O' (MvPolynomial σ O' ⧸ P') := inferInstance
  have hOS : Function.Injective (algebraMap O (MvPolynomial σ O ⧸ P)) := by
    refine (injective_iff_map_eq_zero (algebraMap O (MvPolynomial σ O ⧸ P))).2 fun a ha => ?_
    have h : (C a : MvPolynomial σ O) ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk P (C a) = 0 from ha)
    have : a ∈ P.comap (C : O →+* MvPolynomial σ O) := h
    rw [hC] at this
    exact (Submodule.mem_bot _).1 this
  have hOS' : Function.Injective (algebraMap O' (MvPolynomial σ O' ⧸ P')) := by
    refine (injective_iff_map_eq_zero (algebraMap O' (MvPolynomial σ O' ⧸ P'))).2 fun a ha => ?_
    have h : (C a : MvPolynomial σ O') ∈ P' :=
      Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk P' (C a) = 0 from ha)
    have : a ∈ P'.comap (C : O' →+* MvPolynomial σ O') := h
    rw [hC'] at this
    exact (Submodule.mem_bot _).1 this
  have : FaithfulSMul (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : FaithfulSMul O (MvPolynomial σ O ⧸ P) := (faithfulSMul_iff_algebraMap_injective _ _).2 hOS
  have : FaithfulSMul O' (MvPolynomial σ O' ⧸ P') := (faithfulSMul_iff_algebraMap_injective _ _).2 hOS'
  have : FaithfulSMul O O' := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsAlgebraic (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P') := by
    refine ⟨fun b => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h1 : IsAlgebraic O (algebraMap O' (MvPolynomial σ O' ⧸ P') a) :=
        (Algebra.IsAlgebraic.isAlgebraic (R := O) a).algHom
          (IsScalarTower.toAlgHom O O' (MvPolynomial σ O' ⧸ P'))
      exact h1.extendScalars hOS
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      have h2 : Ideal.Quotient.mk P' (X i) = algebraMap (MvPolynomial σ O ⧸ P) (MvPolynomial σ O' ⧸ P')
          (Ideal.Quotient.mk P (X i)) := by
        rw [hφa, map_X]
      rw [h2]
      exact isAlgebraic_algebraMap _
  have h1 := trdeg_add_eq O O' (A := MvPolynomial σ O' ⧸ P')
  have h2 := trdeg_add_eq O (MvPolynomial σ O ⧸ P) (A := MvPolynomial σ O' ⧸ P')
  rw [trdeg_eq_zero (R := O) (A := O'), zero_add] at h1
  rw [trdeg_eq_zero (R := MvPolynomial σ O ⧸ P) (A := MvPolynomial σ O' ⧸ P'), add_zero] at h2
  exact h1.trans h2.symm
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
