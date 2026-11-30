-- Prove2me | solution 1 for GlobalTheory.expandsAtUpTo_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:16:17.100293+00:00
-- url     : https://prove2.me/submissions/093b763b-6656-4127-bdfb-f0fb4b6b6dd2

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Theorems.hex_df.hex_f7.Thm_GlobalTheory_thickMap_stalkMap_eq_zero
import Theorems.hex_a1.hex_29.Thm_GlobalTheory_stalkMap_gs
import Theorems.hex_3d.hex_c9.Thm_GlobalTheory_stalkMap_gm
import Theorems.hex_d6.hex_a5.Thm_GlobalTheory_thickMap_comp_fGl
import Theorems.hex_28.hex_f5.Thm_GlobalTheory_wv_thickMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
private theorem stalkMap_cst_eq_cst_comp {V : Type} [CommRing V] {Y Z : Scheme.{0}} (τ : Z ⟶ Y) (q : Y ⟶ Sp V) (z : Z)
    (a : V) : (τ.stalkMap z).hom (cst q (τ z) a) = cst (τ ≫ q) z a := by
  unfold cst
  have e1 : gs q (τ z) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom a) =
      gs (𝟙 Y) (τ z) (q ⁻¹ᵁ ⊤) ((q.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom a)) := by
    rw [gs_pull (𝟙 Y) q (τ z) ⊤ (by simp) _, Category.id_comp]
  rw [e1, ← gs_stalkMap τ z (q ⁻¹ᵁ ⊤) (by simp), gs_pull τ q z ⊤ (by simp)]
section
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
private theorem stalkMap_gs_eq_gs_comp {X Y Z : Scheme.{0}} (τ : Z ⟶ Y) (q : Y ⟶ X) (z : Z) (W : X.Opens)
    (a : Γ(X, W)) : (τ.stalkMap z).hom (gs q (τ z) W a) = gs (τ ≫ q) z W a := by
  by_cases hm : q (τ z) ∈ W
  · exact stalkMap_gs τ q z W hm a
  · have hm' : (τ ≫ q) z ∉ W := by simpa using hm
    unfold gs
    rw [dif_neg hm, dif_neg hm', map_zero]
private theorem cst_mul_rings_of_integers {V : Type} [CommRing V] {Z : Scheme.{0}} (q : Z ⟶ Sp V) (z : Z) (a b : V) :
    cst q z (a * b) = cst q z a * cst q z b := by
  unfold cst
  rw [map_mul]
  exact gs_mul q z ⊤ (by simp) _ _
private theorem stalkMap_sval_eq_sval_comp {X Y Y' Z : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)}
    {ε : K → ℤ} (s : LB.Sec (LB.LinComb L φ ε)) (r : Y' ⟶ Y) (τ : Z ⟶ Y') (z : Z) (J : (Z ⟶ X) → L.ι) :
    (τ.stalkMap z).hom (sval s r (τ z) (fun ψ => J (τ ≫ ψ))) = sval s (τ ≫ r) z J := by
  rw [sval_of s r (τ z) _ (fun k => J (τ ≫ r ≫ φ k)) (fun k => rfl),
    sval_of s (τ ≫ r) z J (fun k => J (τ ≫ r ≫ φ k)) (fun k => by rw [Category.assoc])]
  exact stalkMap_gs_eq_gs_comp τ r z _ _
private theorem stalkMap_thickMap_wv_succ_eq_wv {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : UnifPre I D A G) (e : ℕ) (y : (thickObj R I e G).left) (jM : D.toPre.P.L.ι)
    (jL : U.LG.L.ι) (hM : pGl U e y ∈ D.toPre.P.L.U jM) (hL : fGl I G e y ∈ U.LG.L.U jL) :
    ((thickMap R I e G).stalkMap y).hom (wv U (e + 1) (𝟙 _) (thickMap R I e G y) jM jL).val =
      (wv U e (𝟙 _) y jM jL).val := by
  rw [← wv_thickMap U e y jM jL hM hL]
  unfold wv
  refine stalkMap_gm _ _ _ ?_ _
  have hq : thickMap R I e G ≫ pGl U (e + 1) = pGl U e := U.gt_q e
  have hf : thickMap R I e G ≫ fGl I G (e + 1) = fGl I G e := thickMap_comp_fGl I e G
  refine ⟨?_, ?_⟩
  · have h1 : (thickMap R I e G ≫ pGl U (e + 1)) y ∈ D.toPre.P.L.U jM := by rw [hq]; exact hM
    exact Set.mem_iInter.2 fun _ => h1
  · have h1 : (thickMap R I e G ≫ fGl I G (e + 1)) y ∈ U.LG.L.U jL := by rw [hf]; exact hL
    exact Set.mem_iInter.2 fun _ => h1
private theorem stalkMap_val_eq_val_comp_of_good {X Y Y' Z : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)}
    {ε : K → ℤ} (t : LB.Gen (LB.LinComb L φ ε)) (r : Y' ⟶ Y) (τ : Z ⟶ Y') (z : Z) {J : (Z ⟶ X) → L.ι}
    (hJ : Good L z J) :
    (τ.stalkMap z).hom (val t r (τ z) (fun ψ => J (τ ≫ ψ))).val = (val t (τ ≫ r) z J).val := by
  have hm := hJ.mem φ (τ ≫ r)
  simp only [Category.assoc] at hm
  have hm2 : r (τ z) ∈ LB.wchart L φ (fun k => J (τ ≫ r ≫ φ k)) := by simpa using hm
  rw [val_of t r (τ z) _ (fun k => J (τ ≫ r ≫ φ k)) (fun k => rfl),
    val_of t (τ ≫ r) z J (fun k => J (τ ≫ r ≫ φ k)) (fun k => by rw [Category.assoc])]
  exact ((congrArg _ (gs_unit r (τ z) _ hm2 _).symm).trans (stalkMap_gs τ r z _ hm2 _)).trans
    (gs_unit (τ ≫ r) z _ hm _)
end
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal V) D A G)
    (e k : ℕ) (σ : H0 U.LG.L k) (f : ∀ α : D.toPre.X, D.toPre.SecB k α) (S : Finset D.toPre.X) (c : V)
    (h : ExpandsAtUpTo U (e + 1) k σ f S (ϖ * c)) : ExpandsAtUpTo U e k σ f S c := by
  intro y J hJ
  have : Smooth G.hom := U.smooth
  have : Flat G.hom := inferInstance
  have hq : thickMap V (maximalIdeal V) e G ≫ pGl U (e + 1) = pGl U e := U.gt_q e
  have hf : thickMap V (maximalIdeal V) e G ≫ fGl (maximalIdeal V) G (e + 1) = fGl (maximalIdeal V) G e :=
    thickMap_comp_fGl _ e G
  have hJ' : Good D.toPre.P.L (thickMap V (maximalIdeal V) e G y) (fun ψ => J (thickMap V (maximalIdeal V) e G ≫ ψ)) := fun ψ => by
    simpa using hJ (thickMap V (maximalIdeal V) e G ≫ ψ)
  obtain ⟨h1, h2⟩ := h _ _ hJ'
  have key : ∀ t, cst (fGl (maximalIdeal V) G (e + 1) ≫ G.hom) (thickMap V (maximalIdeal V) e G y) (ϖ * c) * t = 0 →
      cst (fGl (maximalIdeal V) G e ≫ G.hom) y c * ((thickMap V (maximalIdeal V) e G).stalkMap y).hom t = 0 := by
    intro t ht
    have h0 := thickMap_stalkMap_eq_zero hϖ G e y
      (t := cst (fGl (maximalIdeal V) G (e + 1) ≫ G.hom) (thickMap V (maximalIdeal V) e G y) c * t)
      (by rw [← _root_.mul_assoc, ← cst_mul_rings_of_integers]; exact ht)
    rwa [map_mul, stalkMap_cst_eq_cst_comp, ← Category.assoc, hf] at h0
  have hT : ∀ α, val (tG U (e + 1) α) (thickMap V (maximalIdeal V) e G) y J = val (tG U e α) (𝟙 _) y J := fun α => by
    have := (val_pull hJ (tG U (e + 1) α) (thickMap V (maximalIdeal V) e G) (𝟙 _)).symm.trans (val_corr hJ (U.gt_t e α) (𝟙 _))
    rwa [Category.id_comp] at this
  refine ⟨fun α hα => ?_, fun jL hL => ?_⟩
  · have := key _ (h1 α hα)
    rwa [stalkMap_sval_eq_sval_comp, hq] at this
  · have hL' : fGl (maximalIdeal V) G (e + 1) (thickMap V (maximalIdeal V) e G y) ∈ U.LG.L.U jL := by
      rw [← hf] at hL; simpa using hL
    have hM : pGl U e y ∈ D.toPre.P.L.U (J (pGl U e)) := hJ (pGl U e)
    have := key _ (h2 jL hL')
    convert this using 2
    symm
    rw [map_sub, map_mul, map_sum, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]
    refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (Finset.sum_congr rfl fun α _ => ?_)
    · have hj : J (thickMap V (maximalIdeal V) e G ≫ pGl U (e + 1)) = J (pGl U e) := by rw [hq]
      simp only [hj]
      exact congrArg (· ^ k) (stalkMap_thickMap_wv_succ_eq_wv U e y _ jL hM hL)
    · simp only [sv]
      exact (stalkMap_gs_eq_gs_comp (thickMap V (maximalIdeal V) e G) (fGl (maximalIdeal V) G (e + 1)) y _ _).trans (by rw [hf])
    · rw [map_mul, stalkMap_sval_eq_sval_comp, stalkMap_val_eq_val_comp_of_good _ _ _ _ hJ, Category.comp_id, hT, hq]
end GlobalTheory
