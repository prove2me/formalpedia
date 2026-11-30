-- Prove2me | solution 1 for GlobalTheory.HomExtension.exists_image_point_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:24.036577+00:00
-- url     : https://prove2.me/submissions/d73fe67d-d8d9-4dff-af69-157b6ad7c0ad

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_ca.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianTorsionFiniteAndClosedPointFiniteOrde
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Theorems.hex_5b.hex_40.Thm_GlobalTheory_HomExtension_exists_image_point_dvr
import Theorems.hex_d1.hex_58.Thm_GlobalTheory_HomExtension_finite_residueField_integralClosure_padicInt
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_padicAlgCl_integral_points
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
open GlobalTheory
open GlobalTheory.HomExtension
namespace GlobalTheory.HomExtension
theorem _root_.solution
    (hext : ∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K]
      [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'],
      IsSemiAbelian G → IsSemiAbelian G' →
      ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶
        (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f →
        ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f)
    {Z U : Scheme.{0}} (π : Z ⟶ Sp ℤ) [LocallyOfFiniteType π] (j : U ⟶ Z) [IsOpenImmersion j]
    {G G' : Over Z} [GrpObj G] [GrpObj G'] (hG : IsSemiAbelian G)
    (hG' : IsSemiAbelian G') (φ : (Over.pullback j).obj G ⟶ (Over.pullback j).obj G') [IsMonHom φ]
    (p : ℕ) [Fact p.Prime] (a : Sp (OO p) ⟶ G.left) (a₀ : Sp (PadicAlgCl p) ⟶ pullback G.hom j)
    (ha : a₀ ≫ pullback.fst G.hom j = gPt p ≫ a) (n : ℕ)
    (hn : ∀ (K : Type) [Field K] (t : Sp K ⟶ Z) (x : Over.mk t ⟶ G),
      Set.range x.left = {a (cPt p)} → x ^ n = 1) :
    ∃ b : Sp (OO p) ⟶ G'.left, b ≫ G'.hom = a ≫ G.hom ∧
      gPt p ≫ b = a₀ ≫ φ.left ≫ pullback.fst G'.hom j ∧
      ∃ (k : Type) (_ : Field k) (_ : Finite k) (t : Sp k ⟶ Z) (x : Over.mk t ⟶ G'),
        x ^ n = 1 ∧ b (cPt p) ∈ Set.range x.left := by
  have := hG.smooth
  obtain ⟨K, hK, H⟩ := padicAlgCl_integral_points.2 G.left (G.hom ≫ π) p a
  obtain ⟨i, a₁, hi, hloc, rfl⟩ := H K le_rfl
  let V : Type := integralClosure ℤ_[p] K
  let g : Sp K ⟶ Sp V := spMap (algebraMap V K)
  let d : Sp (PadicAlgCl p) ⟶ Sp K := spMap K.val.toRingHom
  have hd : d ≫ g = gPt p ≫ spMap i := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact (hi x).symm
  have hsub : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hr : Set.range (g ≫ a₁) ⊆ Set.range (pullback.fst G.hom j) := by
    rintro _ ⟨s, rfl⟩
    let pt : Sp (PadicAlgCl p) := (⊥ : PrimeSpectrum (PadicAlgCl p))
    refine ⟨a₀ pt, ?_⟩
    rw [← Scheme.Hom.comp_apply, ha, ← reassoc_of% hd, Scheme.Hom.comp_apply d]
    exact congrArg _ (Subsingleton.elim _ _)
  let a₂ : Sp K ⟶ pullback G.hom j := IsOpenImmersion.lift (pullback.fst G.hom j) (g ≫ a₁) hr
  have ha₂ : a₂ ≫ pullback.fst G.hom j = g ≫ a₁ := IsOpenImmersion.lift_fac _ _ _
  have hda : d ≫ a₂ = a₀ := by
    rw [← cancel_mono (pullback.fst G.hom j), Category.assoc, ha₂, reassoc_of% hd, ha]
  obtain ⟨b, hb₁, hb₂, hb₃⟩ := exists_image_point_dvr hext j hG hG' φ V K a₁ a₂ ha₂
  have hcl : spMap i (cPt p) = IsLocalRing.closedPoint V := IsLocalRing.comap_closedPoint i
  let k : Type := IsLocalRing.ResidueField V
  let r : Sp k ⟶ Sp V := spMap (IsLocalRing.residue V)
  have hrc : ∀ s, r s = IsLocalRing.closedPoint V := fun s => by
    rw [Subsingleton.elim (α := PrimeSpectrum k) s (IsLocalRing.closedPoint k)]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue V)
  have hkey : ∀ {Y : Scheme.{0}} (c : Sp V ⟶ Y) (s : Sp k), (r ≫ c) s = (spMap i ≫ c) (cPt p) :=
    fun c s => (Scheme.Hom.comp_apply _ _ _).trans ((congrArg c ((hrc s).trans hcl.symm)).trans
      (Scheme.Hom.comp_apply _ _ _).symm)
  let x : Over.mk ((r ≫ a₁) ≫ G.hom) ⟶ G := Over.homMk (r ≫ a₁) rfl
  have hx : x ^ n = 1 := hn k _ x (by
    ext w
    change w ∈ Set.range (r ≫ a₁) ↔ _
    exact ⟨fun ⟨s, h⟩ => h.symm.trans (hkey a₁ s),
      fun h => ⟨IsLocalRing.closedPoint k, (hkey a₁ _).trans h.symm⟩⟩)
  obtain ⟨x', hx', hx''⟩ := hb₃ _ r _ x n rfl hx
  refine ⟨spMap i ≫ b, by rw [Category.assoc, hb₁, Category.assoc], ?_, k, inferInstance,
    finite_residueField_integralClosure_padicInt p K, _, x', hx'', IsLocalRing.closedPoint k, ?_⟩
  · rw [← reassoc_of% hd, hb₂, reassoc_of% hda]
  · rw [hx']
    exact hkey b _
end GlobalTheory.HomExtension
