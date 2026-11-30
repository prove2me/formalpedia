-- Prove2me | solution 1 for GlobalTheory.Relabel.fibre_ext_of_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:28.554438+00:00
-- url     : https://prove2.me/submissions/8961bc41-ef3a-4ff8-bed9-d9edab3e0471

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompat
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_56.hex_3d.Thm_GlobalTheory_PrimePowerTorsion_dense_torsion
import Theorems.hex_98.hex_f7.Thm_GlobalTheory_TorsionDense_dense_torsion
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel
namespace GlobalTheory.Relabel
theorem _root_.solution (hL : Laws) {S : Scheme.{0}} (P : PolAV S) {F : Type} [Field F] [IsAlgClosed F]
    (t : Sp F ⟶ S) {n : ℕ} (hn : 2 ≤ n) (hF : (n : F) ≠ 0) {Y : Over S} [IsSeparated Y.hom]
    (f g : Over.mk t ⊗ P.A ⟶ Y)
    (h : ∀ (j : ℕ) (b : Over.mk t ⟶ P.A), b ^ n ^ j = 1 → lift (𝟙 _) b ≫ f = lift (𝟙 _) b ≫ g)
    (b : Over.mk t ⟶ P.A) : lift (𝟙 _) b ≫ f = lift (𝟙 _) b ≫ g := by
  obtain ⟨P', β, hβ, -, hm, -⟩ := hL.polBaseChange S _ t P
  have hD := PrimePowerTorsion.dense_torsion hL.ample hL.kerPow hL.irred F P' n hn hF
  have := polAV_isIntegral_of_isAlgClosed F P'
  let X : Over S := Over.mk (P'.A.hom ≫ t)
  have : AlgebraicGeometry.IsReduced X.left := inferInstanceAs (AlgebraicGeometry.IsReduced P'.A.left)
  let s : X ⟶ Over.mk t := Over.homMk P'.A.hom rfl
  let c : X ⟶ P.A := Over.homMk β hβ.w
  let m : X ⟶ Over.mk t ⊗ P.A := lift s c
  have hpt : ∀ (y : Sp F ⟶ P'.A.left) (b : Over.mk t ⟶ P.A), y ≫ P'.A.hom = 𝟙 _ → b.left = y ≫ β →
      (lift (𝟙 _) b).left = y ≫ m.left := fun y b hy hb => by
    let y' : Over.mk t ⟶ X := Over.homMk y (by
      change y ≫ P'.A.hom ≫ t = t
      rw [← Category.assoc, hy, Category.id_comp])
    have e : lift (𝟙 _) b = y' ≫ m := by
      rw [comp_lift]
      congr 1
      · exact Over.OverMorphism.ext hy.symm
      · exact Over.OverMorphism.ext hb
    rw [e]; rfl
  have key : m.left ≫ f.left = m.left ≫ g.left := by
    suffices IsDominant (equalizer.ι (m.left ≫ f.left) (m.left ≫ g.left)) from
      ext_of_isDominant_of_isSeparated Y.hom ((Over.w (m ≫ f)).trans (Over.w (m ≫ g)).symm)
        (equalizer.ι (m.left ≫ f.left) (m.left ≫ g.left)) (equalizer.condition _ _)
    refine ⟨Dense.mono (fun y hy => ?_) hD⟩
    obtain ⟨x, ⟨j, hx⟩, q, rfl⟩ := Set.mem_iUnion₂.1 hy
    let ρ : Over.mk t ⟶ Over.mk ((𝟙_ (Over (Sp F))).hom ≫ t) :=
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.id_comp _))
    let Φ : (𝟙_ (Over (Sp F)) ⟶ P'.A) →* (Over.mk t ⟶ P.A) :=
      MonoidHom.mk' (fun y => ρ ≫ toBase hβ.w y) (fun a b => by rw [hm, MonObj.comp_mul])
    have hΦ : (Φ x).left = x.left ≫ β := Category.id_comp _
    have e := hpt x.left (Φ x) (Over.w x) hΦ
    have h₁ := congrArg Over.Hom.left (h j (Φ x) (by rw [← map_pow, hx, map_one]))
    rw [Over.comp_left, Over.comp_left, e, Category.assoc, Category.assoc] at h₁
    exact ⟨equalizer.lift (f := m.left ≫ f.left) (g := m.left ≫ g.left) x.left h₁ q, by
      rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  have hb : b.left ≫ P.A.hom = 𝟙 _ ≫ t := (Over.w b).trans (Category.id_comp _).symm
  have e := hpt (hβ.lift b.left (𝟙 _) hb) b (hβ.lift_snd _ _ _) (hβ.lift_fst _ _ _).symm
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left, e, Category.assoc, Category.assoc, key]
end GlobalTheory.Relabel
