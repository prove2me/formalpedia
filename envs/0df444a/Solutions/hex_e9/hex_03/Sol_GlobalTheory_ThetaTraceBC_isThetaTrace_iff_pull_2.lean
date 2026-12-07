-- Prove2me | solution 2 for GlobalTheory.ThetaTraceBC.isThetaTrace_iff_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:16:12.507605+00:00
-- url     : https://prove2.me/submissions/f667c27e-9716-44fb-b305-17fdd51eb6c1

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Theorems.hex_21.hex_9f.Thm_GlobalTheory_ThetaTraceBC_reps_iff
import Theorems.hex_32.hex_da.Thm_GlobalTheory_ThetaTraceBC_isPullback_whisk
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_ThetaTraceBC_sv_of_pullRel
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_ThetaTraceBC_sum_of_sv_flat
import Theorems.hex_d9.hex_17.Thm_GlobalTheory_ThetaTraceBC_isMulPull_pull
import Theorems.hex_b2.hex_6e.Thm_GlobalTheory_ThetaTraceBC_isRigIso_pull
import Theorems.hex_0e.hex_de.Thm_GlobalTheory_ThetaTraceBC_transl_whisk_left
import Theorems.hex_26.hex_74.Thm_GlobalTheory_ThetaTraceBC_mem_transKer_pull
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_11.hex_d6.Thm_GlobalTheory_ThetaTrace_IsCarried_unique
import Theorems.hex_27.hex_a9.Thm_GlobalTheory_ThetaTrace_IsDescLift_unique
import Theorems.hex_ed.hex_65.Thm_GlobalTheory_ThetaTrace_IsMulPull_unique
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_ThetaTrace_IsRigIso_val_unique
import Theorems.hex_6a.hex_68.Thm_GlobalTheory_ThetaTrace_act_val
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ThetaTrace_exists_isActOf
import Theorems.hex_7e.hex_fd.Thm_GlobalTheory_ThetaTrace_exists_isCarried
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_ThetaTrace_exists_isDescLift
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d2.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_unique
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A}
variable {Y Y' : Scheme.{0}} {x x' : Y ⟶ S} {w w' : Y' ⟶ S} {σ : Over.mk w ⟶ Over.mk x} {σ' : Over.mk w' ⟶ Over.mk x'}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk w ⊗ A).left ⟶ (Over.mk w' ⊗ A).left}
namespace GlobalTheory.ThetaTraceBC
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) [Flat σ.left] [Surjective σ.left]
    (hσ : (σ'.left : Y' ⟶ Y) = σ.left) (hΨ : Ψ' ≫ (σ' ▷ A).left = (σ ▷ A).left ≫ Ψ)
    (h0 : Ψ' ≫ (fst (Over.mk w') A).left = (fst (Over.mk w) A).left)
    (hrat : ∀ c' ∈ transKer A Ψ', ∃ c : Over.mk x ⟶ A, σ ≫ c = c') {p : ℕ}
    {s : LB.Sec (LPow A L.L 1 (Over.mk x))} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
    {u : LB.Sec (LPow A L.L 1 (Over.mk w))} {u' : LB.Sec (LPow A L.L 1 (Over.mk w'))}
    (hu : PullRel L.L 1 (σ ▷ A) s u) (hu' : PullRel L.L 1 (σ' ▷ A) s' u')
    (hβ : ∃ β, IsRigIso A L Ψ ((p : ℤ) ^ 2) β) (hs : ∃ s₁, IsMulPull A L p s s₁) :
    IsThetaTrace A L Ψ p s s' ↔ IsThetaTrace A L Ψ' p u u' := by
  have : Flat (σ ▷ A).left := MorphismProperty.of_isPullback (P := @Flat) (isPullback_whisk σ).flip inferInstance
  have : Surjective (σ ▷ A).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_whisk σ).flip inferInstance
  have := Flat.epi_of_flat_of_surjective (σ ▷ A).left
  have := Flat.epi_of_flat_of_surjective σ.left
  have hinj : Function.Injective (precomp (A := A) σ) := fun a b e =>
    Over.OverMorphism.ext ((cancel_epi σ.left).1 (congrArg (·.left) e))
  have hr := fun {n : ℕ} (r : Fin n → (Over.mk x ⟶ A)) =>
    reps_iff (precomp σ) hinj (mem_transKer_pull hΨ h0) hrat p r
  constructor
  · intro h
    obtain ⟨β, s₁, n, c, hβ, hs, hc, hv⟩ := isThetaTrace_iff.1 h
    obtain ⟨β', hβ', vβ⟩ := isRigIso_pull hσ hΨ h0 hβ
    obtain ⟨u₁, hu₁, v₁⟩ := isMulPull_pull σ hu hs
    refine isThetaTrace_iff.2 ⟨β', u₁, n, fun i => σ ≫ c i, hβ', hu₁, (hr c).2 hc, fun Z r z J hJ => ?_⟩
    rw [sv_of_pullRel hu' _ z hJ, Category.assoc, hΨ, ← Category.assoc, hv _ _ z J hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vβ _ z hJ, sv_of_pullRel v₁ _ z hJ, Category.assoc, Category.assoc, transl_whisk_left]
  · intro h
    obtain ⟨β'', u₂, n, c', hβ'', hu₂, hc', hv⟩ := isThetaTrace_iff.1 h
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨s₁, hs⟩ := hs
    obtain ⟨β', hβ', vβ⟩ := isRigIso_pull hσ hΨ h0 hβ
    obtain ⟨u₁, hu₁, v₁⟩ := isMulPull_pull σ hu hs
    obtain rfl := hu₂.unique hG hA hu₁
    choose c hc using fun i => hrat _ (hc'.1 i)
    obtain rfl : c' = fun i => σ ≫ c i := funext fun i => (hc i).symm
    have hc := (hr c).1 hc'
    obtain ⟨t, ht⟩ := exists_isCarried hβ.2.1 s'
    choose U hcU hU using fun i => exists_isDescLift hβ.2.1 (hc.1 i)
    choose F hF using fun i => exists_isActOf (U i) s₁
    obtain rfl : c = fun i => (U i).pt := funext fun i => (hcU i).symm
    refine ⟨β, s₁, t, n, U, F, hβ, hs, ht, hc, hU, hF, sum_of_sv_flat (σ ▷ A).left fun z J hJ => ?_⟩
    have e := hv _ (𝟙 _) z J hJ
    rw [sv_of_pullRel hu' _ z hJ, Category.id_comp, hΨ] at e
    rw [ht.val _ z hJ, e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_val (hF i) _ z hJ, (hU i).val _ z hJ, Units.val_mul, hβ''.val_unique hG hA hβ' _ z hJ, vβ _ z hJ,
      sv_of_pullRel v₁ _ z hJ, Category.id_comp, transl_whisk_left]
    ring
end GlobalTheory.ThetaTraceBC
