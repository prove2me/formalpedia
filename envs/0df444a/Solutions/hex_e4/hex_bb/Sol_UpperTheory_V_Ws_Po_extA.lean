-- Prove2me | solution 1 for UpperTheory.V.Ws.Po.extA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:48:09.613538+00:00
-- url     : https://prove2.me/submissions/7d3011aa-8747-462b-aaf8-460203d78968

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
import Definitions.hex_81.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrNoeth
import Definitions.hex_17.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ExtGraded
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d2.hex_5d.Thm_UpperTheory_V_Alg_gr_noeth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
private theorem pt_of_ft {K C : Type} [Field K] [IsAlgClosed K] [CommRing C] [Algebra K C] [Nontrivial C]
    [Algebra.FiniteType K C] : Nonempty (C →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  letI := Ideal.Quotient.field m
  haveI : Module.Finite K (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (C ⧸ m)
  exact ⟨(IsAlgClosed.lift : (C ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩
private theorem pt_of_lin {A B K : Type} [CommRing A] [CommRing B] [Field K] [IsAlgClosed K] [Algebra A B]
    [Algebra A K] [Algebra.FiniteType A B] (ρ : B →ₗ[A] K) (h : ρ 1 = 1) : Nonempty (B →ₐ[A] K) := by
  haveI : Nontrivial (TensorProduct A K B) := by
    refine ⟨1, 0, fun e => ?_⟩
    have := congrArg (TensorProduct.lift ((LinearMap.mul A K).compl₂ ρ)) e
    rw [Algebra.TensorProduct.one_def, TensorProduct.lift.tmul, map_zero] at this
    simp [h] at this
  obtain ⟨y⟩ := pt_of_ft (K := K) (C := TensorProduct A K B)
  exact ⟨(y.restrictScalars A).comp Algebra.TensorProduct.includeRight⟩
private theorem ext_graded {O A X K : Type} [CommRing O] [CommRing A] [Algebra O A] [AddCommGroup X]
    [DecidableEq X] (𝒜 : X → Submodule O A) [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) A]
    [Field K] [IsAlgClosed K] [Algebra O K] (y : 𝒜 0 →ₐ[O] K) :
    ∃ ξ : A →ₐ[O] K, ∀ b : 𝒜 0, ξ b = y b := by
  letI : Algebra (𝒜 0) K := (y : 𝒜 0 →+* K).toAlgebra
  have key : ∀ (r : 𝒜 0) (a : A),
      DirectSum.decompose 𝒜 ((r : A) * a) 0 = r * DirectSum.decompose 𝒜 a 0 := by
    intro r a
    apply Subtype.ext
    have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (i := 0) (j := 0) (b := a) r.2
    rw [add_zero] at this
    exact this
  let ρ : A →ₗ[𝒜 0] K :=
    { toFun := fun a => y (DirectSum.decompose 𝒜 a 0)
      map_add' := fun a b => by rw [DirectSum.decompose_add, DirectSum.add_apply, map_add]
      map_smul' := fun r a => by
        show y (DirectSum.decompose 𝒜 ((r : A) * a) 0) = y r * y (DirectSum.decompose 𝒜 a 0)
        rw [key, map_mul] }
  have hρ : ρ 1 = 1 := by
    show y (DirectSum.decompose 𝒜 ((1 : 𝒜 0) : A) 0) = 1
    rw [DirectSum.decompose_coe, DirectSum.of_eq_same, map_one]
  obtain ⟨η⟩ := pt_of_lin ρ hρ
  have hη : ∀ b : 𝒜 0, η b = y b := fun b => η.commutes b
  refine ⟨{ (η : A →+* K) with commutes' := fun r => ?_ }, hη⟩
  exact (hη (algebraMap O (𝒜 0) r)).trans (y.commutes r)
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.Ws.Po
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O X R), (∀ s, W.z s ∈ maximalIdeal R) → ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra O K] (y : W.gr 0 →ₐ[O] K),
      ∃ ξ : W.A →ₐ[O] K, ∀ b : W.gr 0, ξ b = y b := by
  intro O _ _ _ _ X _ _ _ _ R _ _ _ W hz K _ _ _ y
  haveI := (gr_noeth O X R W hz).2.1
  exact ext_graded W.gr y
end UpperTheory.V.Ws.Po
