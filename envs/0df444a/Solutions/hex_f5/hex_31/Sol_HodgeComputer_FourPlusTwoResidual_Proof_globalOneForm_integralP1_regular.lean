-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_regular
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:38:56.586926+00:00
-- url     : https://prove2.me/submissions/ab6b45a9-7d06-4db5-8348-d7a2879b323f

import Definitions.hex_b1.hex_86.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1BundleReg
import Theorems.hex_85.hex_60.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_integralP1_step1
import Theorems.hex_fd.hex_83.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_integralP1_step2

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section BuildIntegralP1Proof

private abbrev integralP1OverlapEquivL_res_left := @IntegralP1Step1Bundle.integralP1OverlapEquivL_res_left HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1

private abbrev integralP1OverlapEquivL_res_right := @IntegralP1Step1Bundle.integralP1OverlapEquivL_res_right HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1

private abbrev exists_dvr_oneForm_of_integralP1_regular_step := @IntegralP1Step1Bundle.exists_dvr_oneForm_of_integralP1_regular_step HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step1

private abbrev integralP1_twoOpen_eq_laurentTraceRes_step := @IntegralP1Step2Bundle.integralP1_twoOpen_eq_laurentTraceRes_step HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_step2

private lemma isIntegral_of_algEquiv_integralClosure {K R M S : Type}
    [Field K] [CommRing R] [CommRing M] [CommRing S]
    [Algebra K R] [Algebra K M] [Algebra K S] [Algebra R M] [IsScalarTower K R M]
    (e : S ≃ₐ[K] ↥(integralClosure R M)) :
    letI : Algebra R S := (e.symm.toRingHom.comp (algebraMap R _)).toAlgebra
    Algebra.IsIntegral R S := by
  let _ : Algebra R S := (e.symm.toRingHom.comp (algebraMap R _)).toAlgebra
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpe⟩ := (e x).2
  refine ⟨p, hp, e.injective ?_⟩
  rw [map_zero]; apply Subtype.ext; rw [ZeroMemClass.coe_zero, ← hpe]
  change (e.toRingHom (Polynomial.eval₂ (e.symm.toRingHom.comp (algebraMap R _)) x p)).1 = _
  rw [Polynomial.hom_eval₂]
  have hcomp : e.toRingHom.comp (e.symm.toRingHom.comp (algebraMap R ↥(integralClosure R M))) =
      algebraMap R _ := RingHom.ext fun b => e.apply_symm_apply _
  rw [hcomp]
  change (algebraMap ↥(integralClosure R M) M)
    (Polynomial.eval₂ (algebraMap R ↥(integralClosure R M)) (e.toRingHom x) p) = _
  rw [Polynomial.hom_eval₂]; rfl

private lemma isIntegral_of_algEquiv_p1Inf {K R M S : Type}
    [Field K] [CommRing R] [Field M] [CommRing S]
    [Algebra K R] [Algebra K M] [Algebra K S] [Algebra R[T;T⁻¹] M]
    [IsScalarTower K R[T;T⁻¹] M]
    (e : S ≃ₐ[K] ↥(P1InfSubalg K R M)) (φ : R[X] →ₐ[K] S)
    (hφ : ∀ p, (e (φ p)).1 = invPolyToM K R M p) :
    ∀ b : S, @IsIntegral R[X] S _ _ φ.toRingHom.toAlgebra b := by
  intro b
  let _ : Algebra R[X] M := (invPolyToM K R M).toRingHom.toAlgebra
  obtain ⟨p, hp, hpe⟩ := (e b).2
  refine ⟨p, hp, e.injective ?_⟩
  rw [map_zero]; apply Subtype.ext; rw [ZeroMemClass.coe_zero, ← hpe]
  change (e.toRingHom (Polynomial.eval₂ φ.toRingHom b p)).1 = _
  rw [Polynomial.hom_eval₂]
  have hcomp : ((Subalgebra.val (P1InfSubalg K R M)).toRingHom.comp e.toRingHom).comp φ.toRingHom =
      (invPolyToM K R M).toRingHom := RingHom.ext fun q => hφ q
  change (Subalgebra.val (P1InfSubalg K R M)).toRingHom
    (Polynomial.eval₂ (e.toRingHom.comp φ.toRingHom) (e.toRingHom b) p) = _
  rw [Polynomial.hom_eval₂, ← RingHom.comp_assoc, hcomp]; rfl

private theorem exists_dvr_oneForm_of_integralP1_cover_aux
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
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M).sX W 2 1)
    (hc : HodgeComputer.CechDeRham.cechDiff (integralP1GlueData K D M).sX W 2 1 c = 0)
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
    ∃ ηD : KaehlerDifferential K D,
      (⟨ExteriorAlgebra.ι L (KaehlerDifferential.map K K D L ηD), by
          change _ ∈ (LinearMap.range (ExteriorAlgebra.ι L)) ^ 1
          rw [pow_one]; exact LinearMap.mem_range_self _ _⟩ : HodgeComputer.CechDeRham.deRhamModule K L 1) =
        FptCech.laurentTraceRes (K := K) (D := L) (F := F) (M := M)
          (FptCech.baseChangeKaehlerBasis bD) ↥(integralClosure L[T;T⁻¹] M)
          (HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (K := K) (D := D) (L := L) (F := F) (M := M) hLF ϖ hϖ).toAlgHom.comp
            (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf) := by
  have hU₀L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₀) :=
    (integralP1GlueData K D M).isAffineOpen_U₀.ι_basicOpen_preimage (integralP1VarpiX K D M ϖ)
  have hU₁L : IsAffineOpen (integralP1J K D M ϖ ⁻¹ᵁ (integralP1GlueData K D M).U₁) :=
    (integralP1GlueData K D M).isAffineOpen_U₁.ι_basicOpen_preimage (integralP1VarpiX K D M ϖ)
  have hWcovL : ⨆ i : Fin m, integralP1J K D M ϖ ⁻¹ᵁ W i = ⊤ := by
    apply Opens.ext; ext x
    simp only [SetLike.mem_coe, Opens.mem_iSup, Opens.mem_top, iff_true]
    have hx : (integralP1J K D M ϖ).base x ∈ ⨆ i : Fin m, W i := by rw [hWcov]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  have hcL : HodgeComputer.CechDeRham.cechDiff (integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
      (fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) 2 1
      (FptCech.cechPullback (f := integralP1J K D M ϖ)
        (sX' := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sX := (integralP1GlueData K D M).sX)
        (V := fun i => integralP1J K D M ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun _ => le_refl _) 2 1 c) = 0 := by
    rw [FptCech.cechDiff_cechPullback, hc, map_zero]
  obtain ⟨ηD, hηD⟩ := exists_dvr_oneForm_of_integralP1_regular_step (K := K) (D := D) (L := L) (F := F) (M := M)
    hLF bD ϖ hϖ h01L_eq h01L_res_left φinfL hintInfL h01L_res_right hφinfL
    W hWaff hWcov c hc hU₀L hU₁L hWcovL hcL
  exact ⟨ηD, hηD.trans (integralP1_twoOpen_eq_laurentTraceRes_step (K := K) (D := D) (L := L) (F := F) (M := M)
    hLF bD ϖ hϖ h01L_eq h01L_res_left φinfL hintInfL h01L_res_right hφinfL
    W hWaff c hU₀L hU₁L hWcovL hcL L_lift)⟩

/-- **Master One-Call Regularity Wrapper (`exists_dvr_oneForm_of_integralP1_cover`):**
Given `X = (integralP1GlueData K D M).scheme` with generic fiber `XL = (X.basicOpen ϖ_X).toScheme`
and ANY finite affine cover `W` of `X`, ANY closed Čech 1-cocycle `c ∈ Z¹(W, Ω²)`, and ANY
generic-fiber `TwoOpenLift` `L_lift` of `j^* c` on `XL`, there exists a **regular DVR 1-form**
`η ∈ Ω¹_{D/K}` whose image in `deRhamModule K L 1` equals `laurentTraceRes` of `L_lift.θ₀inf`! -/
theorem exists_dvr_oneForm_of_integralP1_cover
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
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    {m : ℕ} (W : Fin m → (integralP1GlueData K D M).scheme.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (c : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M).sX W 2 1)
    (hc : HodgeComputer.CechDeRham.cechDiff (integralP1GlueData K D M).sX W 2 1 c = 0)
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
    haveI : Algebra.FormallyEtale D L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
    ∃ ηD : KaehlerDifferential K D,
      (⟨ExteriorAlgebra.ι L (KaehlerDifferential.map K K D L ηD), by
          change _ ∈ (LinearMap.range (ExteriorAlgebra.ι L)) ^ 1
          rw [pow_one]; exact LinearMap.mem_range_self _ _⟩ : HodgeComputer.CechDeRham.deRhamModule K L 1) =
        FptCech.laurentTraceRes (K := K) (D := L) (F := F) (M := M)
          (FptCech.baseChangeKaehlerBasis bD) ↥(integralClosure L[T;T⁻¹] M)
          (HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (K := K) (D := D) (L := L) (F := F) (M := M) hLF ϖ hϖ).toAlgHom.comp
            (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf) := by
  let G := integralP1GlueData K D M
  let ϖ_X := integralP1VarpiX K D M ϖ
  let j := integralP1J K D M ϖ
  have _ : Algebra.FormallyEtale D L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors D)
  let e0L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀) ≃ₐ[K] ↥(integralClosure L[X] M) :=
    integralP1Equiv0L hLF ϖ hϖ
  let e1L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁) ≃ₐ[K] ↥(P1InfSubalg K L M) :=
    integralP1Equiv1L hLF ϖ hϖ
  let e01L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁) ≃ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
    integralP1OverlapEquivL hLF ϖ hϖ
  let _ : Algebra L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) :=
    (e01L.symm.toRingHom.comp (algebraMap L[T;T⁻¹] ↥(integralClosure L[T;T⁻¹] M))).toAlgebra
  let _ : Algebra (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) M :=
    ((algebraMap ↥(integralClosure L[T;T⁻¹] M) M).comp e01L.toRingHom).toAlgebra
  have _ : IsScalarTower K L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K _ x = e01L.symm (algebraMap L[T;T⁻¹] _ (algebraMap K L[T;T⁻¹] x))
      rw [← IsScalarTower.algebraMap_apply K L[T;T⁻¹] ↥(integralClosure L[T;T⁻¹] M), e01L.symm.commutes]
  have _ : IsScalarTower K (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K M x = (e01L (algebraMap K _ x)).1
      rw [e01L.commutes]; exact IsScalarTower.algebraMap_apply K ↥(integralClosure L[T;T⁻¹] M) M x
  have _ : IsScalarTower L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) M :=
    IsScalarTower.of_algebraMap_eq fun b => by
      change algebraMap L[T;T⁻¹] M b = (e01L (e01L.symm (algebraMap L[T;T⁻¹] _ b))).1
      rw [e01L.apply_symm_apply]; rfl
  have _ : Algebra.IsIntegral L[T;T⁻¹] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀ ⊓ j ⁻¹ᵁ G.U₁)) :=
    isIntegral_of_algEquiv_integralClosure e01L
  let _ : Algebra L[X] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀)) :=
    (e0L.symm.toRingHom.comp (algebraMap L[X] ↥(integralClosure L[X] M))).toAlgebra
  let _ : Algebra (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀)) M :=
    ((algebraMap ↥(integralClosure L[X] M) M).comp e0L.toRingHom).toAlgebra
  have _ : IsScalarTower K L[X] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K _ x = e0L.symm (algebraMap L[X] _ (algebraMap K L[X] x))
      rw [← IsScalarTower.algebraMap_apply K L[X] ↥(integralClosure L[X] M), e0L.symm.commutes]
  have _ : IsScalarTower K (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀)) M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K M x = (e0L (algebraMap K _ x)).1
      rw [e0L.commutes]; exact IsScalarTower.algebraMap_apply K ↥(integralClosure L[X] M) M x
  have _ : IsScalarTower L[X] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀)) M :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change algebraMap L[X] M p = (e0L (e0L.symm (algebraMap L[X] _ p))).1
      rw [e0L.apply_symm_apply]; rfl
  have _ : Algebra.IsIntegral L[X] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀)) :=
    isIntegral_of_algEquiv_integralClosure e0L
  let _ : Algebra (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁)) M :=
    ((Subalgebra.val (P1InfSubalg K L M)).toRingHom.comp e1L.toRingHom).toAlgebra
  have _ : IsScalarTower K (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁)) M :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K M x = (e1L (algebraMap K _ x)).1
      rw [e1L.commutes]; rfl
  let φinfL : L[X] →ₐ[K] HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁) :=
    e1L.symm.toAlgHom.comp
      { toFun := fun p => ⟨invPolyToM K L M p, by
          let _ : Algebra L[X] M := (invPolyToM K L M).toRingHom.toAlgebra
          change IsIntegral L[X] (algebraMap L[X] M p)
          exact isIntegral_algebraMap⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _),
        commutes' := fun x => Subtype.ext ((invPolyToM K L M).commutes x) }
  have hφinfL : ∀ p, (e1L (φinfL p)).1 = invPolyToM K L M p := fun p => by
    dsimp only [φinfL]; rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e1L.apply_symm_apply]; rfl
  have hintInfL : ∀ b : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁),
      @IsIntegral L[X] (HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁)) _ _ φinfL.toRingHom.toAlgebra b :=
    isIntegral_of_algEquiv_p1Inf e1L φinfL hφinfL
  have _ : ((G.scheme.basicOpen ϖ_X).toScheme).IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (G.scheme.basicOpen ϖ_X).ι]; infer_instance⟩
  exact exists_dvr_oneForm_of_integralP1_cover_aux (K := K) (D := D) (L := L) (F := F) (M := M)
    hLF bD ϖ hϖ (fun _ => rfl)
    (AlgHom.ext (integralP1OverlapEquivL_res_left hLF ϖ hϖ)) φinfL hintInfL
    (AlgHom.ext (integralP1OverlapEquivL_res_right hLF ϖ hϖ)) (AlgHom.ext hφinfL)
    W hWaff hWcov c hc L_lift

/-- If `L = Frac(D)` and `F = Frac(L[X])`, then `F = Frac(D[X])`. -/
lemma isFractionRing_poly_of_isFractionRing {D L F : Type*} [CommRing D] [IsDomain D]
    [Field L] [Field F] [Algebra D L] [IsFractionRing D L]
    [Algebra L F] [Algebra D[X] F] [Algebra L[X] F]
    (hDF : ∀ p : D[X], algebraMap D[X] F p = algebraMap L[X] F (Polynomial.map (algebraMap D L) p))
    [IsFractionRing L[X] F] :
    IsFractionRing D[X] F := by
  have hmap_inj : Function.Injective (Polynomial.map (algebraMap D L)) :=
    Polynomial.map_injective _ (IsFractionRing.injective D L)
  have hDF_inj : Function.Injective (algebraMap D[X] F) := fun p q h => by
    rw [hDF p, hDF q] at h
    exact hmap_inj (IsFractionRing.injective L[X] F h)
  have hclear : ∀ p : L[X], ∃ (c : nonZeroDivisors D) (pD : D[X]),
      Polynomial.C (algebraMap D L c.1) * p = Polynomial.map (algebraMap D L) pD := by
    intro p
    induction p using Polynomial.induction_on' with
    | add u v hu hv =>
      obtain ⟨c₁, uD, huD⟩ := hu
      obtain ⟨c₂, vD, hvD⟩ := hv
      refine ⟨c₁ * c₂, Polynomial.C c₂.1 * uD + Polynomial.C c₁.1 * vD, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        ← huD, ← hvD]
      simp only [Submonoid.coe_mul, map_mul]; ring
    | monomial n r =>
      obtain ⟨⟨a, c⟩, hac⟩ := IsLocalization.surj (nonZeroDivisors D) r
      refine ⟨c, Polynomial.monomial n a, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_comm, hac]
  refine
    { map_units := fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero hp (hDF_inj (h0.trans (map_zero _).symm)))
      surj := fun z => by
        obtain ⟨⟨p, ⟨q, hq⟩⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors L[X]) z
        obtain ⟨c₁, pD, hpD⟩ := hclear p
        obtain ⟨c₂, qD, hqD⟩ := hclear q
        have hqD_ne : qD ≠ 0 := fun h0 => by
          rw [h0, Polynomial.map_zero] at hqD
          have hc2 : algebraMap D L c₂.1 ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c₂.2
          exact nonZeroDivisors.ne_zero hq ((mul_eq_zero.mp hqD).resolve_left
            (Polynomial.C_ne_zero.mpr hc2))
        have hden_ne : Polynomial.C c₁.1 * qD ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero c₁.2)) hqD_ne
        refine ⟨⟨Polynomial.C c₂.1 * pD, ⟨Polynomial.C c₁.1 * qD, mem_nonZeroDivisors_of_ne_zero hden_ne⟩⟩, ?_⟩
        change z * algebraMap D[X] F (Polynomial.C c₁.1 * qD) = algebraMap D[X] F (Polynomial.C c₂.1 * pD)
        rw [hDF, hDF, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
          ← hqD, ← hpD, map_mul, map_mul, map_mul, map_mul]
        have hpq' : z * algebraMap L[X] F q = algebraMap L[X] F p := hpq
        linear_combination (algebraMap L[X] F (Polynomial.C (algebraMap D L c₁.1)) *
          algebraMap L[X] F (Polynomial.C (algebraMap D L c₂.1))) * hpq'
      exists_of_eq := fun {x y} hxy => ⟨1, by simp [hDF_inj hxy]⟩ }

/-- If `F = Frac(R[X])` and `R[X] → R[T;T⁻¹] → F` is a scalar tower, then `F = Frac(R[T;T⁻¹])`. -/
lemma isFractionRing_laurent_of_poly {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R[X] F] [Algebra R[T;T⁻¹] F] [IsScalarTower R[X] R[T;T⁻¹] F]
    [IsFractionRing R[X] F] :
    IsFractionRing R[T;T⁻¹] F := by
  have hT_ne : algebraMap R[T;T⁻¹] F (LaurentPolynomial.T 1) ≠ 0 := by
    have h1 : algebraMap R[T;T⁻¹] F (LaurentPolynomial.T 1) = algebraMap R[X] F Polynomial.X := by
      rw [← Polynomial.toLaurent_X]
      exact (IsScalarTower.algebraMap_apply R[X] R[T;T⁻¹] F Polynomial.X).symm
    rw [h1]
    exact fun h0 => Polynomial.X_ne_zero (IsFractionRing.injective R[X] F (h0.trans (map_zero _).symm))
  have hLF_inj : Function.Injective (algebraMap R[T;T⁻¹] F) := by
    intro a b hab
    obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow a
    obtain ⟨m, q, hq⟩ := LaurentPolynomial.exists_T_pow b
    have hTpow : (LaurentPolynomial.T (n : ℤ) : R[T;T⁻¹]) = LaurentPolynomial.T (1 : ℤ) ^ n := by
      rw [LaurentPolynomial.T_pow, mul_one]
    have hTpow' : (LaurentPolynomial.T (m : ℤ) : R[T;T⁻¹]) = LaurentPolynomial.T (1 : ℤ) ^ m := by
      rw [LaurentPolynomial.T_pow, mul_one]
    have h1 : algebraMap R[X] F (Polynomial.X ^ m * p) = algebraMap R[X] F (Polynomial.X ^ n * q) := by
      rw [IsScalarTower.algebraMap_apply R[X] R[T;T⁻¹] F, IsScalarTower.algebraMap_apply R[X] R[T;T⁻¹] F]
      change algebraMap R[T;T⁻¹] F (Polynomial.toLaurent (Polynomial.X ^ m * p)) =
        algebraMap R[T;T⁻¹] F (Polynomial.toLaurent (Polynomial.X ^ n * q))
      simp only [map_mul, map_pow, Polynomial.toLaurent_X, hp, hq, hTpow, hTpow']
      rw [hab]; ring
    have heq := IsFractionRing.injective R[X] F h1
    have heqL := congrArg Polynomial.toLaurent heq
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, hp, hq, hTpow, hTpow'] at heqL
    have hmul : LaurentPolynomial.T ((m + n : ℕ) : ℤ) * a = LaurentPolynomial.T ((m + n : ℕ) : ℤ) * b := by
      rw [Nat.cast_add, LaurentPolynomial.T_add, hTpow', hTpow]
      linear_combination heqL
    have := congrArg (LaurentPolynomial.T (-((m + n : ℕ) : ℤ)) * ·) hmul
    simpa [← mul_assoc, ← LaurentPolynomial.T_add] using this
  refine
    { map_units := fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (fun h0 =>
        nonZeroDivisors.ne_zero hp (hLF_inj (h0.trans (map_zero _).symm)))
      surj := fun z => by
        obtain ⟨⟨p, ⟨q, hq⟩⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R[X]) z
        have hqL : Polynomial.toLaurent q ≠ 0 := fun h0 =>
          nonZeroDivisors.ne_zero hq (Polynomial.toLaurent_injective (h0.trans (map_zero _).symm))
        refine ⟨⟨Polynomial.toLaurent p, ⟨Polynomial.toLaurent q, mem_nonZeroDivisors_of_ne_zero hqL⟩⟩, ?_⟩
        change z * algebraMap R[T;T⁻¹] F (algebraMap R[X] R[T;T⁻¹] q) =
          algebraMap R[T;T⁻¹] F (algebraMap R[X] R[T;T⁻¹] p)
        rw [← IsScalarTower.algebraMap_apply R[X] R[T;T⁻¹] F,
          ← IsScalarTower.algebraMap_apply R[X] R[T;T⁻¹] F]
        exact hpq
      exists_of_eq := fun {x y} hxy => ⟨1, by simp [hLF_inj hxy]⟩ }

private theorem integralP1RegularBundle_proof : IntegralP1RegularBundle where
  exists_dvr_oneForm_of_integralP1_cover := @exists_dvr_oneForm_of_integralP1_cover
  isFractionRing_poly_of_isFractionRing := @isFractionRing_poly_of_isFractionRing.{0, 0, 0}
  isFractionRing_laurent_of_poly := @isFractionRing_laurent_of_poly.{0, 0}

end BuildIntegralP1Proof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.IntegralP1RegularBundle :=
  FptGlobalOneForm.integralP1RegularBundle_proof
