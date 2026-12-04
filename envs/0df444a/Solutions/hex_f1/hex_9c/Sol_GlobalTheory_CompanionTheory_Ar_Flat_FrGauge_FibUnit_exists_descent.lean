-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:40.146776+00:00
-- url     : https://prove2.me/submissions/9fd92524-1cd6-416f-89c9-aa498d185272

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAppTopEqOfEffectiveEpi
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_d4.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
import Theorems.hex_e2.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_pb_comp
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_isPullback_whiskerRight
import Theorems.hex_ae.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_isPullback_whiskerLeft
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_pb_act_eq
import Theorems.hex_fc.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_exists_orbit
import Theorems.hex_23.hex_c6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_lift_act__0762d7212950
import Theorems.hex_5c.hex_2d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_lift_act__1b43de6c2d2d
import Theorems.hex_ab.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__unit_276cfc8eaae4
import Theorems.hex_59.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__unit_4052532ab670
import Theorems.hex_3a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__axis_6f670bbea6bd
import Theorems.hex_ac.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_act__axis_02ffb48b24b0
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_FlatDescent_existsUnique_appTop_eq_iff
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}}
variable {G B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj B] {Ch : Type} [AddCommGroup Ch] [Module.Free ℤ Ch]
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
theorem _root_.solution (q : G ⟶ B) [IsMonHom q] [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (i : splitTorus S Ch ⟶ G) [IsMonHom i] (hk : IsPullback i (toUnit _) q (η : 𝟙_ _ ⟶ B))
    [IsIntegral (G ⊗ G).left] (u : Γ((G ⊗ G).left, ⊤)ˣ)
    (h0 : pb (lift (1 : G ⟶ G) (𝟙 G)).left u = 1) (h1 : pb (lift (𝟙 G) (1 : G ⟶ G)).left u = 1) :
    ∃ c : Γ((B ⊗ B).left, ⊤), (lift (fst G G ≫ q) (snd G G ≫ q)).left.appTop.hom c = u.val := by
  have e₀ : pb (1 : splitTorus S Ch ⟶ G ⊗ G).left u = 1 := by
    have : (1 : splitTorus S Ch ⟶ G ⊗ G) = (1 : splitTorus S Ch ⟶ G) ≫ lift (1 : G ⟶ G) (𝟙 G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.one_comp, MonObj.comp_one]
    rw [this, Over.comp_left, pb_comp, h0, map_one]
  have i₁ : pb (act₁ i).left u = pb (snd (splitTorus S Ch) (G ⊗ G)).left u := by
    refine pb_act_eq (G ⊗ G) (act₁ i) (act₁_unit i) 1 u ?_ e₀
    rw [act₁_axis, Over.comp_left, pb_comp, h1, map_one]
  have i₂ : pb (act₂ i).left u = pb (snd (splitTorus S Ch) (G ⊗ G)).left u := by
    refine pb_act_eq (G ⊗ G) (act₂ i) (act₂_unit i) 1 u ?_ e₀
    rw [act₂_axis, Over.comp_left, pb_comp, h0, map_one]
  have j₁ : ∀ {Z : Over S} (s : Z ⟶ splitTorus S Ch) (y : Z ⟶ G ⊗ G),
      pb (lift s y ≫ act₁ i).left u = pb y.left u := fun s y => by
    rw [Over.comp_left, pb_comp, i₁, ← pb_comp, ← Over.comp_left, lift_snd]
  have j₂ : ∀ {Z : Over S} (s : Z ⟶ splitTorus S Ch) (y : Z ⟶ G ⊗ G),
      pb (lift s y ≫ act₂ i).left u = pb y.left u := fun s y => by
    rw [Over.comp_left, pb_comp, i₂, ← pb_comp, ← Over.comp_left, lift_snd]
  let qo : G ⊗ G ⟶ B ⊗ B := lift (fst G G ≫ q) (snd G G ≫ q)
  have hfac : qo = (q ▷ G) ≫ (B ◁ q) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [qo]
  let r := qo.left
  have hr : r = (q ▷ G).left ≫ (B ◁ q).left := by
    simp only [r]; rw [hfac, Over.comp_left]
  have : Flat (q ▷ G).left := MorphismProperty.of_isPullback (isPullback_whiskerRight q G).flip ‹_›
  have : Flat (B ◁ q).left := MorphismProperty.of_isPullback (isPullback_whiskerLeft q B).flip ‹_›
  have : Surjective (q ▷ G).left := MorphismProperty.of_isPullback (isPullback_whiskerRight q G).flip ‹_›
  have : Surjective (B ◁ q).left := MorphismProperty.of_isPullback (isPullback_whiskerLeft q B).flip ‹_›
  have : QuasiCompact (q ▷ G).left := MorphismProperty.of_isPullback (isPullback_whiskerRight q G).flip ‹_›
  have : QuasiCompact (B ◁ q).left := MorphismProperty.of_isPullback (isPullback_whiskerLeft q B).flip ‹_›
  have : Flat r := by rw [hr]; infer_instance
  have : Surjective r := by rw [hr]; infer_instance
  have : QuasiCompact r := by rw [hr]; infer_instance
  have hp := IsPullback.of_hasPullback r r
  have hW : r ≫ (B ⊗ B).hom = (G ⊗ G).hom := Over.w qo
  let P : Over S := Over.mk (pullback.fst r r ≫ (G ⊗ G).hom)
  let g : P ⟶ G ⊗ G := Over.homMk (pullback.fst r r) rfl
  let g' : P ⟶ G ⊗ G := Over.homMk (pullback.snd r r) (by
    show pullback.snd r r ≫ (G ⊗ G).hom = pullback.fst r r ≫ (G ⊗ G).hom
    rw [← hW, pullback.condition_assoc])
  have hq : g ≫ qo = g' ≫ qo := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have hq₁ : (g ≫ fst G G) ≫ q = (g' ≫ fst G G) ≫ q := by
    have := congrArg (· ≫ fst B B) hq
    simpa [qo] using this
  have hq₂ : (g ≫ snd G G) ≫ q = (g' ≫ snd G G) ≫ q := by
    have := congrArg (· ≫ snd B B) hq
    simpa [qo] using this
  obtain ⟨s₁, hs₁⟩ := exists_orbit q i hk _ _ hq₁
  obtain ⟨s₂, hs₂⟩ := exists_orbit q i hk _ _ hq₂
  have hg' : g' = lift s₂ (lift s₁ g ≫ act₁ i) ≫ act₂ i := by
    rw [lift_act₂, lift_act₁]
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hs₁
    · simpa using hs₂
  have key : pb g'.left u = pb g.left u := by
    rw [hg', j₂, j₁]
  obtain ⟨c, hc, -⟩ := (GlobalTheory.FlatDescent.existsUnique_appTop_eq_iff r hp u.val).2
    (congrArg Units.val key).symm
  exact ⟨c, hc⟩
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
