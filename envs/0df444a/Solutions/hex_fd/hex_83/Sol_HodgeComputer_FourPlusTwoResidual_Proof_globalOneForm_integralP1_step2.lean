-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step2
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:36:37.990257+00:00
-- url     : https://prove2.me/submissions/49fbe49b-5feb-48cc-a40b-03ad5bd8e08d

import Definitions.hex_f0.hex_35.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1BundleStep2
import Theorems.hex_85.hex_60.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_integralP1_step1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section BuildIntegralP1Step2Proof

private abbrev integralP1OverlapEquivL_res_left := @IntegralP1Step1Bundle.integralP1OverlapEquivL_res_left HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1

private abbrev integralP1OverlapEquivL_res_right := @IntegralP1Step1Bundle.integralP1OverlapEquivL_res_right HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1

private theorem integralP1_twoOpen_eq_laurentTraceRes
    {K L F M : Type} [Field K] [CharZero K] [Field L] [Field F] [Field M]
    [Algebra K L] [Algebra K F] [Algebra K M] [Algebra L F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F] [Algebra F M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bL : Module.Basis (Fin 1) L (KaehlerDifferential K L))
    {X : Scheme.{0}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ U₁ : X.Opens} (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
    [Algebra L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁))]
    [Algebra (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) M]
    [IsScalarTower K L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) M]
    [IsScalarTower L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁))]
    [Algebra L[X] (HodgeComputer.CechDeRham.Sec sX U₀)]
    [Algebra (HodgeComputer.CechDeRham.Sec sX U₀) M]
    [IsScalarTower K L[X] (HodgeComputer.CechDeRham.Sec sX U₀)]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec sX U₀) M]
    [IsScalarTower L[X] (HodgeComputer.CechDeRham.Sec sX U₀) M]
    [Algebra.IsIntegral L[X] (HodgeComputer.CechDeRham.Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) M).comp
      (HodgeComputer.CechDeRham.secRes sX inf_le_left) = IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec sX U₀) M)
    [Algebra (HodgeComputer.CechDeRham.Sec sX U₁) M] [IsScalarTower K (HodgeComputer.CechDeRham.Sec sX U₁) M]
    (φinf : L[X] →ₐ[K] HodgeComputer.CechDeRham.Sec sX U₁)
    (hintInf : ∀ b : HodgeComputer.CechDeRham.Sec sX U₁, @IsIntegral L[X] (HodgeComputer.CechDeRham.Sec sX U₁) _ _ φinf.toRingHom.toAlgebra b)
    (hres₁ : (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) M).comp
      (HodgeComputer.CechDeRham.secRes sX inf_le_right) = IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec sX U₁) M)
    (hφinf : (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec sX U₁) M).comp φinf = invPolyToM K L M)
    (e01 : HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁) →ₐ[K] ↥(integralClosure L[T;T⁻¹] M))
    (he01_M : (IsScalarTower.toAlgHom K ↥(integralClosure L[T;T⁻¹] M) M).comp e01 =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) M)
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i)) (hWcov : ⨆ i : Fin m, W i = ⊤)
    {c : HodgeComputer.CechDeRham.cechObj sX W 2 1} (hc : HodgeComputer.CechDeRham.cechDiff sX W 2 1 c = 0)
    (L_lift : FptCech.TwoOpenLift sX U₀ U₁ W 2 c) :
    FptCech.twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
        bL sX hU₀ hU₁ W hWaff hWcov c hc =
      FptCech.laurentTraceRes (K := K) (D := L) (F := F) (M := M)
        bL ↥(integralClosure L[T;T⁻¹] M) (HodgeComputer.CechDeRham.deRhamMap e01 2 L_lift.θ₀inf) := by
  have hliftL := FptCech.twoOpenCechTraceRes_eq_of_lift_and_coboundary (K := K) (D := L) (F := F) (M := M)
    bL sX hU₀ hU₁ hres₀ φinf hintInf hres₁ hφinf W hWaff hWcov hc 0
    (by rw [sub_self, map_zero]) L_lift
  rw [hliftL]
  let ωL := Classical.choose (FptCech.trace_twoForm_regular_laurent (K := K) (D := L) (F := F) (M := M)
    bL (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) L_lift.θ₀inf)
  have hωL := Classical.choose_spec (FptCech.trace_twoForm_regular_laurent (K := K) (D := L) (F := F) (M := M)
    bL (HodgeComputer.CechDeRham.Sec sX (U₀ ⊓ U₁)) L_lift.θ₀inf)
  rw [FptCech.laurentTraceRes_spec _ _ L_lift.θ₀inf ωL hωL]
  symm
  refine FptCech.laurentTraceRes_spec _ _ _ ωL ?_
  rw [← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.deRhamMap_comp, he01_M]
  exact hωL

private theorem integralP1_twoOpen_eq_laurentTraceRes_step
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing L[X] F] [IsFractionRing L[T;T⁻¹] F]
    [FiniteDimensional F M]
    [Algebra.FormallyEtale D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    [Algebra L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower K L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [Algebra.IsIntegral L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))]
    [Algebra L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [IsScalarTower K L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [IsScalarTower L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M]
    [Algebra.IsIntegral L[X] (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))]
    [Algebra (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [IsScalarTower K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M]
    [(((integralP1GlueData K D M).scheme.basicOpen (integralP1VarpiX K D M ϖ)).toScheme).IsSeparated]
    (h01L_eq : ∀ x, algebraMap (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
        integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M x =
      (integralP1OverlapEquivL hLF ϖ hϖ x).1)
    (h01L_res_left :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) inf_le_left) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)) M)
    (φinfL : L[X] →ₐ[K] HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))
    (hintInfL : ∀ b : HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁),
      @IsIntegral L[X] _ _ _ φinfL.toRingHom.toAlgebra b)
    (h01L_res_right :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
          integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) inf_le_right) =
      IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M)
    (hφinfL :
      (IsScalarTower.toAlgHom K (HodgeComputer.CechDeRham.Sec (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) M).comp φinfL =
      (IsScalarTower.toAlgHom K L[T;T⁻¹] M).comp (FptCech.toLaurentInvAlgHom K L))
    {m : ℕ} (W : Fin m → (integralP1GlueData K D M).scheme.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (c : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M).sX W 2 1)
    (hU₀L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀))
    (hU₁L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁))
    (hWcovL : ⨆ i : Fin m, integralP1J K D M ϖ ⁻¹ᵁ W i = ⊤)
    (hcL : HodgeComputer.CechDeRham.cechDiff (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2 1
        (FptCech.cechPullback (f := integralP1J K D M ϖ)
          (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
          (sX := (integralP1GlueData K D M).sX)
          (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
          rfl (fun _ => le_refl _) 2 1 c) = 0)
    (L_lift : FptCech.TwoOpenLift
      (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀)
      (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun _ => le_refl _) 2 1 c)) :
    FptCech.twoOpenCechTraceRes (K := K) (D := L) (F := F) (M := M)
      (FptCech.baseChangeKaehlerBasis bD)
      (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      hU₀L hU₁L
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i)
      (fun i => (hWaff i).ι_basicOpen_preimage (integralP1VarpiX K D M ϖ))
      hWcovL
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun _ => le_refl _) 2 1 c) hcL =
      FptCech.laurentTraceRes (K := K) (D := L) (F := F) (M := M)
        (FptCech.baseChangeKaehlerBasis bD) ↥(integralClosure L[T;T⁻¹] M)
        (HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (K := K) (D := D) (L := L) (F := F) (M := M) hLF ϖ hϖ).toAlgHom.comp
          (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf) :=
  integralP1_twoOpen_eq_laurentTraceRes (K := K) (L := L) (F := F) (M := M)
    (FptCech.baseChangeKaehlerBasis bD)
    (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
    hU₀L hU₁L h01L_res_left φinfL hintInfL h01L_res_right hφinfL
    ((integralP1OverlapEquivL hLF ϖ hϖ).toAlgHom.comp
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX) (fun _ hx => hx)))
    (AlgHom.ext fun x => by
      have hid : HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
          (le_refl (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
            integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) = AlgHom.id K _ :=
        HodgeComputer.CechDeRham.secRes_id _ _
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      change ((integralP1OverlapEquivL hLF ϖ hϖ)
        (HodgeComputer.CechDeRham.secRes (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
          (le_refl (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀ ⊓
            integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁)) x)).1 = algebraMap _ M x
      rw [hid, AlgHom.id_apply]
      exact (h01L_eq x).symm)
    (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i)
    (fun i => (hWaff i).ι_basicOpen_preimage (integralP1VarpiX K D M ϖ)) hWcovL hcL L_lift

private theorem integralP1Step2Bundle_proof : IntegralP1Step2Bundle where
  integralP1_twoOpen_eq_laurentTraceRes_step := @integralP1_twoOpen_eq_laurentTraceRes_step

end BuildIntegralP1Step2Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.IntegralP1Step2Bundle :=
  FptGlobalOneForm.integralP1Step2Bundle_proof
