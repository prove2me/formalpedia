-- Prove2me | solution 1 for GlobalTheory.Serre.lie_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:17:50.790232+00:00
-- url     : https://prove2.me/submissions/afe14530-d4ba-4f9e-a0fa-873a8d51a3e5

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_5d.hex_27.Thm_GlobalTheory_Serre_Lie_hom_smul_left
import Theorems.hex_f0.hex_73.Thm_GlobalTheory_Serre_Lie_isLieBasis_basis
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_Serre_Lie_map_kernel
import Theorems.hex_81.hex_64.Thm_GlobalTheory_Serre_IsTensor_lieEquiv_smul
import Theorems.hex_db.hex_77.Thm_GlobalTheory_Serre_IsTensor_mapLeft_lieEquiv
import Theorems.hex_d0.hex_f0.Thm_GlobalTheory_Serre_IsTensor_lieEquivLine_smul
import Theorems.hex_1b.hex_13.Thm_GlobalTheory_Serre_IsTensor_lieMult
import Theorems.hex_b3.hex_35.Thm_GlobalTheory_Serre_IsTensor_detCond
import Theorems.hex_94.hex_98.Thm_GlobalTheory_Serre_IsTensor_lieMult_line
import Theorems.hex_4c.hex_29.Thm_GlobalTheory_Serre_IsTensor_isInternal_eig
import Theorems.hex_79.hex_12.Thm_GlobalTheory_GrpTangent_epsScale_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open GlobalTheory.GrpTangent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
open NumberField
namespace GlobalTheory.Serre
theorem _root_.solution :
    (∀ (R O : Type) [CommRing R] [CommRing O] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
      (a : OAct O G),
      (∀ w : epsR R ⟶ G, IsTangent w ↔ ∃ v : Lie a, v.hom = w) ∧
      Function.Injective (Lie.hom : Lie a → _) ∧
      (∀ v w : Lie a, (v + w).hom = v.hom * w.hom) ∧
      (∀ (r : R) (v : Lie a), (r • v).hom.left = spMap (epsScaleR r) ≫ v.hom.left) ∧
      (∀ (x : O) (v : Lie a), (x • v).hom = v.hom ≫ a.act x) ∧
      (∀ (r : R) (x : O) (v : Lie a), r • x • v = x • r • v) ∧
      (∀ (n : ℕ) (v : Fin n → (epsR R ⟶ G)),
        IsLieBasis v ↔ ∃ u : Module.Basis (Fin n) R (Lie a), ∀ i, (u i).hom = v i) ∧
      ∀ (H K : Over (Sp R)) [GrpObj H] [IsCommMonObj H] [GrpObj K] [IsCommMonObj K] (b : OAct O H)
        (c : OAct O K) (i : K ⟶ G) (f : G ⟶ H) [IsMonHom i] [IsMonHom f],
        IsPullback i (toUnit K) f η[H] →
          Function.Injective (Lie.map c a i) ∧ Function.Exact (Lie.map c a i) (Lie.map a b f)) ∧
    (∀ (R O : Type) [CommRing R] [CommRing O] (G H : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
      [GrpObj H] [IsCommMonObj H] (a : OAct O G) (b : OAct O H) (M : Type) [AddCommGroup M]
      [Module O M] (h : IsTensor H b G a M),
      (∀ (m : M) (v : Lie a), (h.lieEquiv (m ⊗ₜ v)).hom = v.hom ≫ h.tmul m) ∧
      (∀ (r : R) (z : M ⊗[O] Lie a),
        h.lieEquiv ((DistribSMul.toLinearMap O (Lie a) r).lTensor M z) = r • h.lieEquiv z) ∧
      ∀ (H' : Over (Sp R)) [GrpObj H'] [IsCommMonObj H'] (b' : OAct O H') (M' : Type)
        [AddCommGroup M'] [Module O M'] (h' : IsTensor H' b' G a M') (φ : M →ₗ[O] M')
        (z : M ⊗[O] Lie a),
        Lie.map b b' (h.mapLeft h' φ) (h.lieEquiv z) = h'.lieEquiv (φ.rTensor _ z)) ∧
    (∀ (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
      (R : Type) [CommRing R] [Algebra (𝓞 K) R] (G H : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
      [GrpObj H] [IsCommMonObj H] (a : OAct (𝓞 K) G) (b : OAct (𝓞 K) H) (M : Type) [AddCommGroup M]
      [Module (𝓞 K) M] [Module (𝓞 E) M] [IsScalarTower (𝓞 K) (𝓞 E) M] (h : IsTensor H b G a M)
      (v : epsR R ⟶ G), IsLieBasis ![v] →
      (∀ x, (v ≫ a.act x).left = spMap (epsScaleR (algebraMap (𝓞 K) R x)) ≫ v.left) →
      ∃ e : R ⊗[𝓞 K] M ≃ₗ[R] Lie (h.algAct (𝓞 E)), (∀ m, (e (1 ⊗ₜ m)).hom = v ≫ h.tmul m) ∧
        ∀ (x : 𝓞 E) (r : R) (m : M), e (r ⊗ₜ (x • m)) = x • e (r ⊗ₜ m)) ∧
    (∀ (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
      (S : Scheme.{0}) (G H : Over S) [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
      (a : OAct (𝓞 K) G) (b : OAct (𝓞 K) H) (M : Type) [AddCommGroup M] [Module (𝓞 K) M]
      [Module (𝓞 E) M] [IsScalarTower (𝓞 K) (𝓞 E) M] [Module.Finite (𝓞 E) M]
      [Module.Projective (𝓞 E) M] (h : IsTensor H b G a M) (k : Type) [Field k] [CharZero k]
      (t : Sp k ⟶ S),
      (∀ (τ : 𝓞 E →+* k) (n : ℕ), LieMult a t (τ.comp (algebraMap (𝓞 K) (𝓞 E))) n →
        LieMult (h.algAct (𝓞 E)) t τ (n * Module.finrank (𝓞 E) M)) ∧
      ∀ [IsCMField E] (X : Host E) (D : Datum X) (ρ : k) (r : 𝓞 K) (p₀ q₀ : ℕ),
        algebraMap (𝓞 K) (𝓞 E) r = X.rt →
        (∀ σ : 𝓞 K →+* k, (σ r = ρ → LieMult a t σ p₀) ∧ (σ r ≠ ρ → LieMult a t σ q₀)) →
        D.p = p₀ * Module.finrank (𝓞 E) M → D.q = q₀ * Module.finrank (𝓞 E) M →
        DetCond D (h.algAct (𝓞 E)) t ρ) ∧
    (∀ (K E : Type) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
      (k : Type) [Field k] [CharZero k] (G H : Over (Sp k)) [GrpObj G] [IsCommMonObj G] [GrpObj H]
      [IsCommMonObj H] (a : OAct (𝓞 K) G) (b : OAct (𝓞 K) H)
      (I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (h : IsTensor H b G a I) (v : epsR k ⟶ G),
      I ≠ 0 → IsLieBasis ![v] →
      (∀ τ₀ : 𝓞 K →+* k, (∀ x, (v ≫ a.act x).left = spMap (epsScaleR (τ₀ x)) ≫ v.left) →
        ∀ τ : 𝓞 E →+* k,
          (τ.comp (algebraMap (𝓞 K) (𝓞 E)) = τ₀ → LieMult (h.algAct (𝓞 E)) (𝟙 _) τ 1) ∧
          (τ.comp (algebraMap (𝓞 K) (𝓞 E)) ≠ τ₀ → LieMult (h.algAct (𝓞 E)) (𝟙 _) τ 0)) ∧
      ∀ [Algebra K k] [DecidableEq (E →ₐ[K] k)],
        (∀ x : E, ((minpoly K x).map (algebraMap K k)).Splits) →
        (∀ x : 𝓞 K, (v ≫ a.act x).left = spMap (epsScaleR (algebraMap K k x)) ≫ v.left) →
        DirectSum.IsInternal fun σ : E →ₐ[K] k ↦
          Lie.eig (h.algAct (𝓞 E)) ((σ : E →+* k).comp (algebraMap (𝓞 E) E))) := by
  refine ⟨fun R O _ _ G _ _ a ↦ ⟨fun w ↦ ⟨fun hw ↦ ⟨Lie.mk a w hw, rfl⟩, ?_⟩, fun _ _ ↦ Lie.ext,
      Lie.hom_add, Lie.hom_smul_left, Lie.hom_act_smul, smul_comm,
      fun n v ↦ ⟨fun hv ↦ ⟨Lie.basis a hv, Lie.hom_basis hv⟩, ?_⟩,
      fun H K _ _ _ _ b c i f _ _ h ↦ Lie.map_kernel h⟩,
    fun R O _ _ G H _ _ _ _ a b M _ _ h ↦ ⟨h.hom_lieEquiv_tmul, h.lieEquiv_smul,
      fun H' _ _ b' M' _ _ h' ↦ h.mapLeft_lieEquiv h'⟩,
    fun K E _ _ _ _ _ R _ _ G H _ _ _ _ a b M _ _ _ _ h v hv hτ ↦
      ⟨h.lieEquivLine _ hv hτ, fun m ↦ ?_, fun x r m ↦ h.lieEquivLine_smul hv hτ x (r ⊗ₜ m)⟩,
    fun K E _ _ _ _ _ S G H _ _ _ _ a b M _ _ _ _ _ _ h k _ _ t ↦ ⟨fun τ n ↦ h.lieMult t τ,
      fun X D ρ r p₀ q₀ hr ↦ h.detCond D t ρ r hr⟩,
    fun K E _ _ _ _ _ k _ _ G H _ _ _ _ a b I h v hI hv ↦
      ⟨fun τ₀ ↦ h.lieMult_line hI hv, fun hk ↦ h.isInternal_eig hI hk hv⟩⟩
  · rintro ⟨v, rfl⟩
    exact v.isTangent
  · rintro ⟨u, hu⟩
    obtain rfl : (fun i ↦ (u i).hom) = v := funext hu
    exact Lie.isLieBasis_basis u
  · rw [IsTensor.hom_lieEquivLine_tmul, epsScale_one, Category.id_comp]
end GlobalTheory.Serre
