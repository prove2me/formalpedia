-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.mv_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:20:29.110443+00:00
-- url     : https://prove2.me/submissions/76f4dd56-5501-47c7-a2a3-042ce5c23f28

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
import Theorems.hex_51.hex_8f.Thm_UpperTheory_MayerVietorisKummerChernClass_inv_EG
import Theorems.hex_04.hex_a2.Thm_UpperTheory_MayerVietorisKummerChernClass_exists_theta
import Theorems.hex_6f.hex_58.Thm_UpperTheory_MayerVietorisKummerChernClass_mv_core
import Theorems.hex_0d.hex_17.Thm_UpperTheory_MayerVietorisKummerChernClass_isUnit_Gq
import Theorems.hex_89.hex_0b.Thm_UpperTheory_MayerVietorisKummerChernClass_vert_self
import Theorems.hex_d4.hex_2f.Thm_UpperTheory_MayerVietorisKummerChernClass_pull_pull
import Theorems.hex_60.hex_6f.Thm_UpperTheory_MayerVietorisKummerChernClass_pull_eq
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_T_firstChernClassTateTwist_cocycle_unique_natural_additive
import Theorems.hex_8e.hex_fa.Thm_GlobalTheory_T_kummerClassOfUnit_cocycle_natural_additive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q]
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution (q : ℕ) [NeZero q] {A B X : Spc} (f : A ⟶ X) (g : B ⟶ X) (L : X ⟶ ofCat (glCat 1))
    (w₁ : ∀ T : Scheme.{0}, Sx A 0 T → (Γ(T, ⊤))ˣ) (w₂ : ∀ T : Scheme.{0}, Sx B 0 T → (Γ(T, ⊤))ˣ)
    (u : pullback f g ⟶ sch.obj (Gq q)) (hX : Inv q X) (h₁ : IsTrivBy (f ≫ L) w₁) (h₂ : IsTrivBy (g ≫ L) w₂)
    (hu : ∀ (T : Scheme.{0}) (y : Sx (pullback f g) 0 T), Units.map (show T ⟶ Gq q from y.map u).appTop.hom.toMonoidHom (tq q) =
      w₁ T (y.map (pullback.fst f g)) * (w₂ T (y.map (pullback.snd f g)))⁻¹) :
    IsMVd f g (tw q 1) 1 (pull _ u _ _ (kappa q)) (-(c1 q L).cast (by norm_num) rfl) := by
  obtain ⟨Z, -, a, b, c⟩ := (GlobalTheory.T.firstChernClassTateTwist_cocycle_unique_natural_additive q).1 (pr q) (inv_EG q)
  have hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1 := ⟨a, b, c⟩
  obtain ⟨Θ, hΘ0, hΘ1, hΘ⟩ := exists_theta Z hZ
  obtain ⟨ζ, hζ, z0, z1, z2⟩ := (GlobalTheory.T.firstChernClassTateTwist_cocycle_unique_natural_additive q).1 L hX
  have hζC : IsC q (fun _ x => lineUnit L x) ζ.1 := ⟨z0, z1, z2⟩
  obtain ⟨κ, hκc, k1, k2⟩ := (GlobalTheory.T.kummerClassOfUnit_cocycle_natural_additive q).1 (Gq q) (tq q) (isUnit_Gq q)
  have hA := inv_map (q := q) f hX
  have hB := inv_map (q := q) g hX
  let V₁ := Wmap w₁ hA h₁.1
  let V₂ := Wmap w₂ hB h₂.1
  obtain ⟨τ, hτ⟩ := mv_core Z hZ Θ hΘ0 hΘ1 κ.1 k2 k1 (pullback.fst f g ≫ V₁) (pullback.snd f g ≫ V₂) u (by
    intro T y
    have a1 : (y.map (pullback.fst f g ≫ V₁)).1 0 = w₁ T (y.map (pullback.fst f g)) :=
      congrArg (w₁ T) (vert_self (y.map (pullback.fst f g)))
    have a2 : (y.map (pullback.snd f g ≫ V₂)).1 0 = w₂ T (y.map (pullback.snd f g)) :=
      congrArg (w₂ T) (vert_self (y.map (pullback.snd f g)))
    rw [a1, a2, div_eq_mul_inv]
    exact hu T y)
  let zc := zcomp (Cocycle.ofHom ((chains (ZMod q)).map u)) κ (zero_add 1)
  have hzc : δ 1 2 zc.1 = 0 := (Cocycle.mem_iff 1 2 (by norm_num) _).1 zc.2
  let γ : Cocycle ((chains (ZMod q)).obj (pullback f g)) (res _ (tw q 1)) 1 :=
    Cocycle.mk (zc.1 + δ 0 1 τ) 2 (by norm_num) (by rw [δ_add, hzc, δ_δ, add_zero])
  have hγ : CohomologyClass.mk γ = CohomologyClass.mk zc := by
    rw [← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
    refine ⟨0, by norm_num, τ, ?_⟩
    change δ 0 1 τ = (zc.1 + δ 0 1 τ) - zc.1
    abel
  have hd : ∀ {E : Spc} (V : E ⟶ EG q), δ 1 2 ((Cochain.ofHom ((chains (ZMod q)).map V)).comp Θ (zero_add 1)) =
      -(Cochain.ofHom ((chains (ZMod q)).map V)).comp Z.1 (zero_add 2) := by
    intro E V
    rw [δ_ofHom_comp, hΘ, Cochain.comp_neg]
  refine ⟨γ, -ζ, (Cochain.ofHom ((chains (ZMod q)).map V₁)).comp Θ (zero_add 1),
    (Cochain.ofHom ((chains (ZMod q)).map V₂)).comp Θ (zero_add 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hγ]
    change _ = pull _ u _ _ (kum q (tq q))
    rw [← hκc]
    rfl
  · exact (CohomologyClass.mk_neg ζ).trans (congrArg Neg.neg hζ)
  · rw [← pull_pull, ← pull_pull]
    exact hτ
  · refine (hd V₁).trans ?_
    rw [← pull_eq f L w₁ hX h₁ Z hZ ζ hζC]
    exact (Cochain.comp_neg _ _ _).symm
  · refine (hd V₂).trans ?_
    rw [← pull_eq g L w₂ hX h₂ Z hZ ζ hζC]
    exact (Cochain.comp_neg _ _ _).symm
end UpperTheory.MayerVietorisKummerChernClass
