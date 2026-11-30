-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_totalIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:25:56.770659+00:00
-- url     : https://prove2.me/submissions/f5af0db5-b289-4c66-b281-d32491907258

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A']
  {g : A'.left ⟶ A.left}
namespace GlobalTheory.GeomPointSections
theorem _root_.solution (hg : IsPullback g A'.hom A.hom f)
    (hmul : ∀ (T : Over S') (x y : T ⟶ A'), toBase hg.w (x * y) = toBase hg.w x * toBase hg.w y) :
    ∃ (h : (baseOver S' ⊗ A').left ⟶ (Over.mk f ⊗ A).left) (k : (Over.mk f ⊗ A).left ⟶ (baseOver S' ⊗ A').left),
      k ≫ h = 𝟙 _ ∧ h ≫ k = 𝟙 _ ∧ (snd (baseOver S') A').left ≫ g = h ≫ (snd (Over.mk f) A).left ∧
      h ≫ (fst (Over.mk f) A).left = (fst (baseOver S') A').left ∧
      ∀ x' : baseOver S' ⟶ A', ∃ x : Over.mk f ⟶ A,
        (translPt A' x').left ≫ g = h ≫ (translPt A x).left ∧
        (translT A' x').left ≫ h = h ≫ (translT A x).left := by
  have c' : (fst (baseOver S') A').left = (baseOver S' ⊗ A').hom :=
    (Category.comp_id _).symm.trans (Over.w (fst (baseOver S') A'))
  have c'' : (snd (baseOver S') A').left ≫ A'.hom = (fst (baseOver S') A').left :=
    (Over.w (snd (baseOver S') A')).trans c'.symm
  let u : Over.mk ((baseOver S' ⊗ A').hom ≫ f) ⟶ Over.mk f :=
    Over.homMk (fst (baseOver S') A').left (congrArg (· ≫ f) c')
  let H : Over.mk ((baseOver S' ⊗ A').hom ≫ f) ⟶ Over.mk f ⊗ A := lift u (toBase hg.w (snd (baseOver S') A'))
  have h₁ : H.left ≫ (fst (Over.mk f) A).left = (fst (baseOver S') A').left :=
    congrArg (fun q => q.left) (lift_fst u (toBase hg.w (snd (baseOver S') A')))
  have h₂ : H.left ≫ (snd (Over.mk f) A).left = (snd (baseOver S') A').left ≫ g :=
    congrArg (fun q => q.left) (lift_snd u (toBase hg.w (snd (baseOver S') A')))
  have sq : (snd (Over.mk f) A).left ≫ A.hom = (fst (Over.mk f) A).left ≫ f :=
    (Over.w (snd (Over.mk f) A)).trans (Over.w (fst (Over.mk f) A)).symm
  let T₂ : Over S' := Over.mk (Y := (Over.mk f ⊗ A).left) (fst (Over.mk f) A).left
  let a : T₂ ⟶ baseOver S' := Over.homMk (fst (Over.mk f) A).left (Category.comp_id _)
  let b : T₂ ⟶ A' := Over.homMk (hg.lift _ _ sq) (hg.lift_snd _ _ _)
  have k₁ : (lift a b).left ≫ (fst (baseOver S') A').left = (fst (Over.mk f) A).left :=
    congrArg (fun q => q.left) (lift_fst a b)
  have k₂ : (lift a b).left ≫ (snd (baseOver S') A').left = hg.lift _ _ sq :=
    congrArg (fun q => q.left) (lift_snd a b)
  have ext₁ : ∀ {Z : Scheme.{0}} {r r' : Z ⟶ (Over.mk f ⊗ A).left},
      r ≫ (fst (Over.mk f) A).left = r' ≫ (fst (Over.mk f) A).left →
      r ≫ (snd (Over.mk f) A).left = r' ≫ (snd (Over.mk f) A).left → r = r' := fun e e' => pullback.hom_ext e e'
  have ext₂ : ∀ {Z : Scheme.{0}} {r r' : Z ⟶ (baseOver S' ⊗ A').left},
      r ≫ (fst (baseOver S') A').left = r' ≫ (fst (baseOver S') A').left →
      r ≫ (snd (baseOver S') A').left ≫ g = r' ≫ (snd (baseOver S') A').left ≫ g → r = r' := fun e e' =>
    pullback.hom_ext e (hg.hom_ext ((Category.assoc _ _ _).trans (e'.trans (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) c'').trans (e.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) c'')).symm))))
  have k₃ : (lift a b).left ≫ (snd (baseOver S') A').left ≫ g = (snd (Over.mk f) A).left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) k₂).trans (hg.lift_fst _ _ _))
  refine ⟨H.left, (lift a b).left, ext₁ ?_ ?_, ext₂ ?_ ?_, h₂.symm, h₁, fun x' => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (k₁.trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (k₃.trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k₁).trans (h₁.trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) k₃).trans (h₂.trans (Category.id_comp _).symm))
  · let x : Over.mk f ⟶ A := Over.homMk (x'.left ≫ g) ((Over.w (toBase hg.w x')).trans (Category.id_comp f))
    have e₀ : H ≫ fst (Over.mk f) A ≫ x = toBase hg.w (fst (baseOver S') A' ≫ x') :=
      (lift_fst_assoc _ _ _).trans (Over.OverMorphism.ext (Category.assoc _ _ _).symm)
    have e₁ : H ≫ translPt A x = toBase hg.w (translPt A' x') := by
      refine (MonObj.comp_mul H (fst (Over.mk f) A ≫ x) (snd (Over.mk f) A)).trans
        (Eq.trans ?_ (hmul _ (fst (baseOver S') A' ≫ x') (snd (baseOver S') A')).symm)
      rw [e₀, lift_snd]
    have e₂ : (translPt A' x').left ≫ g = H.left ≫ (translPt A x).left := (congrArg (fun q => q.left) e₁).symm
    have t₁ : (translT A x).left ≫ (fst (Over.mk f) A).left = (fst (Over.mk f) A).left :=
      congrArg (fun q => q.left) (lift_fst (fst (Over.mk f) A) (translPt A x))
    have t₂ : (translT A x).left ≫ (snd (Over.mk f) A).left = (translPt A x).left :=
      congrArg (fun q => q.left) (lift_snd (fst (Over.mk f) A) (translPt A x))
    have t₁' : (translT A' x').left ≫ (fst (baseOver S') A').left = (fst (baseOver S') A').left :=
      congrArg (fun q => q.left) (lift_fst (fst (baseOver S') A') (translPt A' x'))
    have t₂' : (translT A' x').left ≫ (snd (baseOver S') A').left = (translPt A' x').left :=
      congrArg (fun q => q.left) (lift_snd (fst (baseOver S') A') (translPt A' x'))
    refine ⟨x, e₂, ext₁ ?_ ?_⟩
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans t₁')).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) t₁).trans h₁)).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) t₂').trans e₂)))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) t₂)).symm
end GlobalTheory.GeomPointSections
