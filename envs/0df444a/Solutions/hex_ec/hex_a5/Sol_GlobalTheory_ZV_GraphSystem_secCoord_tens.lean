-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.secCoord_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:52:22.695263+00:00
-- url     : https://prove2.me/submissions/ea29cb74-0acd-4bf1-9235-4d5d073c4c20

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_SegreCoord_secCoord_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.ZV.GraphSystem
theorem _root_.solution {A B : LB Y} {σ₁ σ₂ : Type} {s : σ₁ → A.Sec} {t : σ₂ → B.Sec} {R : Type} [CommRing R]
    {x : Sp R ⟶ Y} {v₁ : σ₁ → R} {v₂ : σ₂ → R} (h₁ : SecCoord A s x v₁) (h₂ : SecCoord B t x v₂) :
    SecCoord (tens A B) (fun i : σ₁ × σ₂ => tensSec (s i.1) (t i.2)) x (fun i => v₁ i.1 * v₂ i.2) := by
  obtain ⟨τ₁, g₁, h₁⟩ := h₁
  obtain ⟨τ₂, g₂, h₂⟩ := h₂
  have l₁ : ∀ J, ((tens A B).pull x).U J ≤ (A.pull x).U (fun _ => (J PUnit.unit).1) :=
    fun J y hy => mem_pull.2 (mem_pull.1 hy).1
  have l₂ : ∀ J, ((tens A B).pull x).U J ≤ (B.pull x).U (fun _ => (J PUnit.unit).2) :=
    fun J y hy => mem_pull.2 (mem_pull.1 hy).2
  have gen : ∀ {C : LB Y} {τ : (C.pull x).Gen}, τ.IsGen → ∀ (y : Sp R) j j', x y ∈ C.U j → x y ∈ C.U j' →
      gm (𝟙 _) y _ (τ.s fun _ => j) = gm x y _ (C.g j j') * gm (𝟙 _) y _ (τ.s fun _ => j') := by
    intro C τ g y j j' hj hj'
    have e := (isGen_iff_germ τ).1 g y (fun _ => j) (fun _ => j') (mem_pull.2 hj) (mem_pull.2 hj')
    have e' := gm_pull_g C x (𝟙 _) y (fun _ => j) (fun _ => j') (mem_pull.2 hj) (mem_pull.2 hj')
    rw [Category.id_comp] at e'
    exact e.trans (congrArg (· * _) e')
  have val : ∀ {C : LB Y} (τ : (C.pull x).Gen) (w : C.Sec) (a : R) j (y : Sp R) (hy : x y ∈ C.U j),
      (x.appLE _ _ (RepBC.pull_le C x fun _ => j)).hom (w.f j) =
        resG (Sp R) le_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) *
          (show Γ(Sp R, (C.pull x).U fun _ => j) from (τ.s fun _ => j).val) →
      gs x y _ (w.f j) = SegreCoord.ev y a * (gm (𝟙 _) y _ (τ.s fun _ => j)).val := by
    intro C τ w a j y hy h
    have hy' : y ∈ (C.pull x).U (fun _ => j) := mem_pull.2 hy
    have := congrArg (gs (𝟙 _) y _) h
    refine (SegreCoord.gs_appLE x y _ hy' _).symm.trans (this.trans ((gs_mul _ y _ hy' _ _).trans
      (congrArg₂ (· * ·) ?_ ?_)))
    · exact (gs_res _ y _ hy' _).trans (SegreCoord.ev_eq y _).symm
    · exact gs_unit _ y _ hy' _
  refine SegreCoord.secCoord_mk (fun J => resG _ (l₁ J) (τ₁.s _).val * resG _ (l₂ J) (τ₂.s _).val)
    (fun y j => (gm (𝟙 _) y _ (τ₁.s fun _ => j.1)).val * (gm (𝟙 _) y _ (τ₂.s fun _ => j.2)).val)
    (fun J y hy => ?_) (fun y j _ => (Units.isUnit _).mul (Units.isUnit _)) (fun y j j' hj hj' => ?_)
    (fun y j i hj => ?_)
  · exact (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·)
      ((gs_res _ y _ hy _).trans (gs_unit _ y _ (l₁ J hy) _)) ((gs_res _ y _ hy _).trans (gs_unit _ y _ (l₂ J hy) _)))
  · rw [gen g₁ y j.1 j'.1 hj.1 hj'.1, gen g₂ y j.2 j'.2 hj.2 hj'.2, gm_tens A B x y j j' hj hj']
    simp only [Units.val_mul]
    ring
  · have e : gs x y _ ((tensSec (s i.1) (t i.2)).f j) = gs x y _ ((s i.1).f j.1) * gs x y _ ((t i.2).f j.2) :=
      (gs_mul _ y _ hj _ _).trans (congrArg₂ (· * ·) (gs_res _ y _ hj _) (gs_res _ y _ hj _))
    rw [e, val τ₁ _ _ _ y hj.1 (h₁ i.1 (fun _ => j.1) _), val τ₂ _ _ _ y hj.2 (h₂ i.2 (fun _ => j.2) _), map_mul]
    ring
end GlobalTheory.ZV.GraphSystem
