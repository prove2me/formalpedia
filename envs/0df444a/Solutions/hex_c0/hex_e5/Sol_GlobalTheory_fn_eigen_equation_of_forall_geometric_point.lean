-- Prove2me | solution 1 for GlobalTheory.fn_eigen_equation_of_forall_geometric_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:16.075616+00:00
-- url     : https://prove2.me/submissions/41cf47d8-9c7a-4a32-bbf2-6e6bfa7e9ab4

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_e0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslatePullbackEigensection
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationOfForallGeometricPoint
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPoint
import Theorems.hex_9b.hex_82.Thm_GlobalTheory_EigenSpread_exists_defect_sum
import Theorems.hex_a2.hex_bd.Thm_GlobalTheory_EigenAll_gs_zero
import Theorems.hex_59.hex_4e.Thm_GlobalTheory_section_eq_zero_of_forall_geometric_point
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FieldBaseChange (constVal isoVal)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (V O F : Type) [CommRing V] [CommRing O] [Field F] [IsAlgClosed F] [Algebra O F], Function.Injective (algebraMap O F) → ∀ (β : V →+* O) (G : Over (Spec (CommRingCat.of V))) [GrpObj G], Flat G.hom → ∀ (Z : Over (Spec (CommRingCat.of O))), IsFinite Z.hom → Flat Z.hom → IsReduced (Pdiv.specO O F ⊗ Z).left → ∀ (jZ : Z.left ⟶ G.left), jZ ≫ G.hom = Z.hom ≫ Spec.map (CommRingCat.ofHom β) → ∀ (U : G.left.Opens) (l : ℕ) (c : Fin l → O) (s : Fin l → Γ(G.left, U)) (k : Γ(Z.left, ⊤)), (∀ (T : Over (Spec (CommRingCat.of V))) (e : T.left ⟶ Spec (CommRingCat.of F)) (c₀ : Pdiv.specO O F ⟶ Z) (r g : T ⟶ G), g.left = (e ≫ c₀.left) ≫ jZ → ∀ z : T.left, r.left z ∈ U → (r * g).left z ∈ U → ∑ i, constVal e z (algebraMap O F (c i)) * gs (r * g).left z U (s i) = gs (e ≫ c₀.left) z ⊤ k * ∑ i, constVal e z (algebraMap O F (c i)) * gs r.left z U (s i)) → ∀ (T : Over (Spec (CommRingCat.of V))) (q : T.left ⟶ Z.left) (r g : T ⟶ G), g.left = q ≫ jZ → ∀ z : T.left, r.left z ∈ U → (r * g).left z ∈ U → ∑ i, constVal (q ≫ Z.hom) z (c i) * gs (r * g).left z U (s i) = gs q z ⊤ k * ∑ i, constVal (q ≫ Z.hom) z (c i) * gs r.left z U (s i) := by
  intro V O F _ _ _ _ _ hinj β G _ hG Z hfin hflat hred jZ hj U l c s k hyp
  let Y : Over (Spec (CommRingCat.of O)) :=
    Over.mk (pullback.snd G.hom (Spec.map (CommRingCat.ofHom β)))
  have hY : Flat Y.hom := inferInstanceAs (Flat (pullback.snd G.hom (Spec.map (CommRingCat.ofHom β))))
  let p : (Z ⊗ Y).left ⟶ Z.left := pullback.fst Z.hom Y.hom
  let PV : Over (Spec (CommRingCat.of V)) := Over.mk (p ≫ Z.hom ≫ Spec.map (CommRingCat.ofHom β))
  let r₀ : PV ⟶ G := Over.homMk (pullback.snd Z.hom Y.hom ≫ pullback.fst G.hom (Spec.map (CommRingCat.ofHom β))) (by
    change _ = pullback.fst Z.hom Y.hom ≫ Z.hom ≫ _
    rw [Category.assoc, pullback.condition, pullback.condition_assoc]
    rfl)
  let g₀ : PV ⟶ G := Over.homMk (p ≫ jZ) (by
    change _ = p ≫ Z.hom ≫ _
    rw [Category.assoc, hj])
  obtain ⟨f, hf⟩ := EigenSpread.exists_defect_sum (Y := (Z ⊗ Y).left) (r₀ * g₀).left r₀.left p Z.hom U c s k
  have h0 : f = 0 := by
    refine section_eq_zero_of_forall_geometric_point O F hinj Z Y hfin hflat hred hY _ f fun c₀ => ?_
    refine fn_ext fun x hx => ?_
    rw [EigenAll.gs_zero, gs_pull (𝟙 _) (c₀ ▷ Y).left x _ hx, Category.id_comp, hf _ _ x hx, sub_eq_zero]
    let ρ : Over.mk ((c₀ ▷ Y).left ≫ PV.hom) ⟶ PV := Over.homMk (c₀ ▷ Y).left rfl
    let e : (Pdiv.specO O F ⊗ Y).left ⟶ Spec (CommRingCat.of F) := pullback.fst (Pdiv.specO O F).hom Y.hom
    have e₁ : (c₀ ▷ Y).left ≫ p = e ≫ c₀.left := Over.whiskerRight_left_fst c₀
    have e₂ : (e ≫ c₀.left) ≫ Z.hom = e ≫ Spec.map (CommRingCat.ofHom (algebraMap O F)) := by
      rw [Category.assoc, Over.w c₀]
      rfl
    have e₃ : (ρ ≫ r₀ * ρ ≫ g₀).left = (c₀ ▷ Y).left ≫ (r₀ * g₀).left := by
      rw [← MonObj.comp_mul]
      rfl
    have := hyp _ e c₀ (ρ ≫ r₀) (ρ ≫ g₀) (by rw [← e₁, Category.assoc]; rfl) x hx.2 (by rw [e₃]; exact hx.1)
    rw [e₃] at this
    rw [e₁, e₂]
    simp only [FieldBaseChange.constVal_specMap]
    exact this
  intro T q r g hg z hr hrg
  have hT : T.hom = q ≫ Z.hom ≫ Spec.map (CommRingCat.ofHom β) := by
    rw [← Over.w g, hg, Category.assoc, hj]
  let a : T.left ⟶ (Z ⊗ Y).left := pullback.lift q
    (pullback.lift r.left (q ≫ Z.hom) (by rw [Over.w r, hT, Category.assoc]))
    (pullback.lift_snd _ _ _).symm
  have e₁ : a ≫ p = q := pullback.lift_fst _ _ _
  let ρ : T ⟶ PV := Over.homMk a (by
    change a ≫ p ≫ _ = _
    rw [← Category.assoc, e₁, hT])
  have e₂ : a ≫ r₀.left = r.left := by
    change a ≫ pullback.snd Z.hom Y.hom ≫ pullback.fst G.hom (Spec.map (CommRingCat.ofHom β)) = _
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  have e₃ : ρ ≫ r₀ = r := Over.OverMorphism.ext e₂
  have e₄ : ρ ≫ g₀ = g := Over.OverMorphism.ext (by
    change a ≫ p ≫ jZ = _
    rw [← Category.assoc, e₁, hg])
  have e₅ : a ≫ (r₀ * g₀).left = (r * g).left := by
    rw [← e₃, ← e₄, ← MonObj.comp_mul]
    rfl
  rw [← e₅] at hrg
  rw [← e₂] at hr
  have := hf _ a z ⟨hrg, hr⟩
  rw [h0, EigenAll.gs_zero, e₁, e₂, e₅] at this
  exact sub_eq_zero.1 this.symm
end GlobalTheory
