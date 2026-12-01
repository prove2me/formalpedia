-- Prove2me | solution 1 for APSCounting893.Main.characteristic_free_generic_fiber_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T19:17:13.064187+00:00
-- url     : https://prove2.me/submissions/b3f5de8b-8269-4d8f-8e24-7c89727435a9

import Definitions.hex_4c.hex_55.Def_APSCounting893_Main_GenericFiberCoordinate
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib
import Theorems.hex_3e.hex_52.Thm_APSCounting893_Main_dominant_generic_fiber_dimension
import Theorems.hex_ad.hex_fa.Thm_APSCounting893_Main_finite_type_field_base_change_dimension
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma extended_generic_fiber_dimension (k B A E : Type)
    [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra B A] [IsScalarTower k B A] [Field E] [Algebra B E]
    (hBA : Function.Injective (algebraMap B A)) (hBE : Function.Injective (algebraMap B E)) :
    ringKrullDim (E ⊗[B] A)+ringKrullDim B=ringKrullDim A := by
  classical
  letI : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  let L := FractionRing B
  let σ : L →ₐ[B] E := IsFractionRing.liftAlgHom (g:=Algebra.ofId B E) hBE
  letI : Algebra L E := σ.toRingHom.toAlgebra
  letI : IsScalarTower B L E := IsScalarTower.of_algebraMap_eq
    (R:=B) (S:=L) (A:=E) (fun b => (σ.commutes b).symm)
  let T := L ⊗[B] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) T :=
    IsLocalization.tensorRight L (nonZeroDivisors B)
  have hNZ : Algebra.algebraMapSubmonoid A (nonZeroDivisors B)≤nonZeroDivisors A :=
    map_le_nonZeroDivisors_of_injective _ hBA le_rfl
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hNZ
  have hDimT := dominant_generic_fiber_dimension k B A hBA
  have hDimBase := finite_type_field_base_change_dimension L E T
  let c := Algebra.TensorProduct.cancelBaseChange B L E E A
  rw [←c.toRingEquiv.ringKrullDim,hDimBase]
  exact hDimT
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma output_algebra_ringHom_agreement {k A Q : Type} [CommRing k] [CommRing A] [CommRing Q]
    [Algebra k A] (f g : A →+* Q) {ι : Type} (F : ι → A)
    (hC : ∀ c : k,f (algebraMap k A c)=g (algebraMap k A c))
    (hF : ∀ i,f (F i)=g (F i))
    (a : A) (ha : a∈Algebra.adjoin k (Set.range F)) : f a=g a := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha;exact hF i
  | algebraMap c => exact hC c
  | add a b ha hb hA hB => rw [map_add,map_add,hA,hB]
  | mul a b ha hb hA hB => rw [map_mul,map_mul,hA,hB]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma generic_tensor_scalar_tower (k B A L : Type) [CommRing k] [CommRing B] [CommRing A]
    [CommRing L] [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
    [Algebra k L] [Algebra B L] [IsScalarTower k B L] :
    letI : Algebra A (L ⊗[B] A) := Algebra.TensorProduct.rightAlgebra
    IsScalarTower k A (L ⊗[B] A) := by
  letI : Algebra A (L ⊗[B] A) := Algebra.TensorProduct.rightAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply k B A]
  change algebraMap k (L ⊗[B] A) c=algebraMap A (L ⊗[B] A) (algebraMap B A (algebraMap k B c))
  rw [←IsScalarTower.algebraMap_apply B A (L ⊗[B] A)]
  exact IsScalarTower.algebraMap_apply k B (L ⊗[B] A) c
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma tensor_polynomial_evaluation {k B E : Type} [CommRing k] [CommRing B] [CommRing E]
    [Algebra k B] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    {n : ℕ} [Algebra B (MvPolynomial (Fin n) k)]
    [IsScalarTower k B (MvPolynomial (Fin n) k)] (p : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval (fun j => Algebra.TensorProduct.includeRight (R:=B) (A:=E)
      (MvPolynomial.X j : MvPolynomial (Fin n) k))
      (MvPolynomial.map (algebraMap k E) p)=
    Algebra.TensorProduct.includeRight (R:=B) (A:=E) p := by
  let T := E ⊗[B] MvPolynomial (Fin n) k
  let φ : MvPolynomial (Fin n) k →ₐ[k] T := (Algebra.TensorProduct.includeRight (R:=B) (A:=E)).restrictScalars k
  have hHom : (MvPolynomial.aeval (fun j => φ (MvPolynomial.X j)) :
      MvPolynomial (Fin n) k →ₐ[k] T)=φ := by
    apply MvPolynomial.algHom_ext
    intro j
    exact MvPolynomial.aeval_X _ _
  rw [MvPolynomial.aeval_map_algebraMap E]
  exact AlgHom.congr_fun hHom p
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma generic_fiber_generators_tensor {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    let B := Algebra.adjoin k (Set.range F)
    let E := FractionRing (MvPolynomial (Fin n) k)
    let T := E ⊗[B] MvPolynomial (Fin n) k
    ∀ i : Fin m,
      MvPolynomial.aeval (fun j =>
        Algebra.TensorProduct.includeRight (R:=B) (A:=E) (MvPolynomial.X j : MvPolynomial (Fin n) k))
        (genericFiberPolynomial F i)=0 := by
  classical
  dsimp only
  let B := Algebra.adjoin k (Set.range F)
  let E := FractionRing (MvPolynomial (Fin n) k)
  let T := E ⊗[B] MvPolynomial (Fin n) k
  intro i
  simp only [genericFiberPolynomial,map_sub]
  rw [sub_eq_zero]
  have hF : F i∈B := Algebra.subset_adjoin (Set.mem_range_self i)
  let b : B := ⟨F i,hF⟩
  have hMap :
      MvPolynomial.aeval (fun j =>
        Algebra.TensorProduct.includeRight (R:=B) (A:=E) (MvPolynomial.X j : MvPolynomial (Fin n) k))
        (MvPolynomial.map (algebraMap k E) (F i))=
      Algebra.TensorProduct.includeRight (R:=B) (A:=E) (F i) := by
    exact tensor_polynomial_evaluation (B:=B) (E:=E) (F i)
  rw [hMap,MvPolynomial.aeval_C]
  exact (Algebra.TensorProduct.includeRight (R:=B) (A:=E)).commutes b
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generic_fiber_output_agreement {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k)
    (a : MvPolynomial (Fin n) k) (ha : a∈Algebra.adjoin k (Set.range F)) :
    Ideal.Quotient.mk (genericFiberIdeal F)
      (MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) a)=
      algebraMap (FractionRing (MvPolynomial (Fin n) k)) (GenericFiberCoordinateRing F)
        (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) a) := by
  let E := FractionRing (MvPolynomial (Fin n) k)
  let Q := GenericFiberCoordinateRing F
  let f : MvPolynomial (Fin n) k →+* Q := (Ideal.Quotient.mk (genericFiberIdeal F)).comp
    (MvPolynomial.map (algebraMap k E))
  let g : MvPolynomial (Fin n) k →+* Q := (algebraMap E Q).comp
    (algebraMap (MvPolynomial (Fin n) k) E)
  change f a=g a
  refine output_algebra_ringHom_agreement (k:=k) (Q:=Q) f g F ?_ ?_ a ha
  · intro c
    change Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.map (algebraMap k E) (MvPolynomial.C c))=
      algebraMap E Q (algebraMap (MvPolynomial (Fin n) k) E (MvPolynomial.C c))
    have hCast : algebraMap (MvPolynomial (Fin n) k) E (MvPolynomial.C c)=algebraMap k E c := by
      change algebraMap (MvPolynomial (Fin n) k) E (algebraMap k (MvPolynomial (Fin n) k) c)=_
      exact (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) E c).symm
    rw [MvPolynomial.map_C,hCast]
    rfl
  · intro i
    have h : Ideal.Quotient.mk (genericFiberIdeal F) (genericFiberPolynomial F i)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    change f (F i)=g (F i)
    change Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.map (algebraMap k E) (F i))=
      Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.C (algebraMap (MvPolynomial (Fin n) k) E (F i)))
    simpa only [genericFiberPolynomial,map_sub,sub_eq_zero] using h
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
noncomputable def compatibleTensorLift (B E A Q : Type)
    [CommRing B] [CommRing E] [CommRing A] [CommRing Q]
    [Algebra B E] [Algebra B A] [Algebra E Q]
    (f : A →+* Q)
    (hB : ∀ b : B,f (algebraMap B A b)=algebraMap E Q (algebraMap B E b)) :
    E ⊗[B] A →ₐ[E] Q := by
  letI : Algebra B Q := Algebra.compHom Q (algebraMap B E)
  letI : IsScalarTower B E Q := IsScalarTower.of_algebraMap_eq
    (R:=B) (S:=E) (A:=Q) (fun b => rfl)
  let φ : A →ₐ[B] Q := {f with commutes' := hB}
  exact Algebra.TensorProduct.lift (Algebra.ofId E Q) φ (fun _ _ => Commute.all _ _)
lemma compatibleTensorLift_tmul (B E A Q : Type)
    [CommRing B] [CommRing E] [CommRing A] [CommRing Q]
    [Algebra B E] [Algebra B A] [Algebra E Q]
    (f : A →+* Q)
    (hB : ∀ b : B,f (algebraMap B A b)=algebraMap E Q (algebraMap B E b))
    (a : E) (b : A) :
    compatibleTensorLift B E A Q f hB (a ⊗ₜ b)=algebraMap E Q a*f b := rfl
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
noncomputable def genericFiberToTensor {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    GenericFiberCoordinateRing F →ₐ[FractionRing (MvPolynomial (Fin n) k)]
      FractionRing (MvPolynomial (Fin n) k) ⊗[Algebra.adjoin k (Set.range F)] MvPolynomial (Fin n) k :=
  Ideal.Quotient.liftₐ (genericFiberIdeal F)
    (MvPolynomial.aeval (fun j => Algebra.TensorProduct.includeRight
      (R:=Algebra.adjoin k (Set.range F)) (A:=FractionRing (MvPolynomial (Fin n) k))
      (MvPolynomial.X j : MvPolynomial (Fin n) k))) (by
        change Ideal.span (Set.range (genericFiberPolynomial F))≤RingHom.ker
          (MvPolynomial.aeval (fun j => Algebra.TensorProduct.includeRight
            (R:=Algebra.adjoin k (Set.range F)) (A:=FractionRing (MvPolynomial (Fin n) k))
            (MvPolynomial.X j : MvPolynomial (Fin n) k))).toRingHom
        apply Ideal.span_le.mpr
        rintro p ⟨i,rfl⟩
        exact generic_fiber_generators_tensor F i)
lemma genericFiberToTensor_mk {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin n) k))) :
    genericFiberToTensor F (Ideal.Quotient.mk (genericFiberIdeal F) p)=
      MvPolynomial.aeval (fun j => Algebra.TensorProduct.includeRight
        (R:=Algebra.adjoin k (Set.range F)) (A:=FractionRing (MvPolynomial (Fin n) k))
        (MvPolynomial.X j : MvPolynomial (Fin n) k)) p := rfl
noncomputable def genericFiberFromTensor {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    FractionRing (MvPolynomial (Fin n) k) ⊗[Algebra.adjoin k (Set.range F)] MvPolynomial (Fin n) k
      →ₐ[FractionRing (MvPolynomial (Fin n) k)] GenericFiberCoordinateRing F := by
  let B := Algebra.adjoin k (Set.range F)
  let E := FractionRing (MvPolynomial (Fin n) k)
  let Q := GenericFiberCoordinateRing F
  let f : MvPolynomial (Fin n) k →+* Q :=
    (Ideal.Quotient.mk (genericFiberIdeal F)).comp (MvPolynomial.map (algebraMap k E))
  exact compatibleTensorLift B E (MvPolynomial (Fin n) k) Q f
    (fun b => generic_fiber_output_agreement F b.1 b.2)
lemma genericFiberFromTensor_tmul {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k)
    (a : FractionRing (MvPolynomial (Fin n) k)) (b : MvPolynomial (Fin n) k) :
    genericFiberFromTensor F (a ⊗ₜ b)=
      algebraMap (FractionRing (MvPolynomial (Fin n) k)) (GenericFiberCoordinateRing F) a*
        Ideal.Quotient.mk (genericFiberIdeal F)
          (MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) b) := rfl
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma genericFiber_from_to {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    (genericFiberFromTensor F).comp (genericFiberToTensor F)=AlgHom.id _ _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change genericFiberFromTensor F
    (genericFiberToTensor F (Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.X j)))=
    Ideal.Quotient.mk (genericFiberIdeal F) (MvPolynomial.X j)
  rw [genericFiberToTensor_mk,MvPolynomial.aeval_X]
  change genericFiberFromTensor F ((1 : FractionRing (MvPolynomial (Fin n) k)) ⊗ₜ
    (MvPolynomial.X j : MvPolynomial (Fin n) k))=_
  rw [genericFiberFromTensor_tmul,map_one,one_mul,MvPolynomial.map_X]
lemma genericFiber_to_from {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    (genericFiberToTensor F).comp (genericFiberFromTensor F)=AlgHom.id _ _ := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change genericFiberToTensor F (genericFiberFromTensor F (a ⊗ₜ b))=a ⊗ₜ b
  rw [genericFiberFromTensor_tmul,map_mul,AlgHom.commutes,genericFiberToTensor_mk,
    tensor_polynomial_evaluation]
  simp
lemma generic_fiber_tensor_equivalence_proof {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    Nonempty ((FractionRing (MvPolynomial (Fin n) k) ⊗[Algebra.adjoin k (Set.range F)]
      MvPolynomial (Fin n) k) ≃ₐ[FractionRing (MvPolynomial (Fin n) k)]
        GenericFiberCoordinateRing F) := by
  exact ⟨(AlgEquiv.ofAlgHom (genericFiberToTensor F) (genericFiberFromTensor F)
    (genericFiber_to_from F) (genericFiber_from_to F)).symm⟩
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma output_algebra_generic_fiber_dimension_proof {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    ringKrullDim (GenericFiberCoordinateRing F)+
      ringKrullDim (Algebra.adjoin k (Set.range F))=n := by
  classical
  let A := MvPolynomial (Fin n) k
  let B := Algebra.adjoin k (Set.range F)
  let E := FractionRing A
  letI : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range F)
  have hBE : Function.Injective (algebraMap B E) :=
    (IsFractionRing.injective A E).comp Subtype.val_injective
  have hTensor := extended_generic_fiber_dimension k B A E Subtype.val_injective hBE
  obtain ⟨e⟩ := generic_fiber_tensor_equivalence_proof F
  have hEq : ringKrullDim (E ⊗[B] A)=ringKrullDim (GenericFiberCoordinateRing F) :=
    ringKrullDim_eq_of_ringEquiv (R:=E ⊗[B] A) (S:=GenericFiberCoordinateRing F) e.toRingEquiv
  rw [←hEq]
  change ringKrullDim (E ⊗[B] A)+ringKrullDim B=n
  rw [hTensor,MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
end APSCounting893.Main
end Component_9

section Component_10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma imageClosure_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (imageClosure F) = RingHom.ker (MvPolynomial.aeval F).toRingHom := by
  rw [imageClosure,vanishingIdeal_zClosure,image_vanishingIdeal_eq_kernel]
  rfl

noncomputable def imageCoordinateAlgebraMap {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : CoordinateRing (imageClosure F) →ₐ[K] MvPolynomial (Fin n) K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval F) (fun p hp => by
    rw [imageClosure_vanishingIdeal_eq_kernel] at hp
    exact hp)

lemma imageCoordinateAlgebraMap_mk {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) :
    imageCoordinateAlgebraMap F (Ideal.Quotient.mk (vanishingIdeal K (imageClosure F)) p) =
      MvPolynomial.aeval F p := rfl

lemma imageCoordinateAlgebraMap_injective {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : Function.Injective (imageCoordinateAlgebraMap F) := by
  apply (injective_iff_map_eq_zero (imageCoordinateAlgebraMap F).toRingHom).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [imageClosure_vanishingIdeal_eq_kernel]
  change MvPolynomial.aeval F p = 0
  change imageCoordinateAlgebraMap F (Ideal.Quotient.mk _ p) = 0 at hx
  rw [imageCoordinateAlgebraMap_mk] at hx
  exact hx

lemma imageCoordinateAlgebraMap_coordinate {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (j : Fin m) :
    imageCoordinateAlgebraMap F (coordinate (imageClosure F) j) = F j := by
  change imageCoordinateAlgebraMap F (Ideal.Quotient.mk _ (MvPolynomial.X j)) = F j
  rw [imageCoordinateAlgebraMap_mk,MvPolynomial.aeval_X]

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma image_closure_output_algebra_dimension {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (F : PolynomialMap k n m) :
    RSCapacity.algDim (imageClosure F)=ringKrullDim (Algebra.adjoin k (Set.range F)) := by
  change ringKrullDim (MvPolynomial (Fin m) k ⧸ vanishingIdeal k (imageClosure F))=_
  rw [imageClosure_vanishingIdeal_eq_kernel]
  rw [←MvPolynomial.aeval_range]
  exact (Ideal.quotientKerEquivRange (MvPolynomial.aeval (R:=k) F)).toRingEquiv.ringKrullDim
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma characteristic_free_generic_fiber_dimension_proof {k : Type} [Field k] [Infinite k]
    {n m : ℕ} (F : PolynomialMap k n m) :
    ringKrullDim (GenericFiberCoordinateRing F)+RSCapacity.algDim (imageClosure F)=n := by
  rw [image_closure_output_algebra_dimension]
  exact output_algebra_generic_fiber_dimension_proof F
end APSCounting893.Main
end Component_13

open APSCounting893.Main
theorem solution {k : Type} [Field k] [Infinite k]
    {n m : ℕ} (F : PolynomialMap k n m) :
    ringKrullDim (GenericFiberCoordinateRing F)+RSCapacity.algDim (imageClosure F)=n := by
  exact characteristic_free_generic_fiber_dimension_proof F
