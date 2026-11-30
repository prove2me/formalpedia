-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.open_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:20.147146+00:00
-- url     : https://prove2.me/submissions/e7ea0e39-28e4-4ffa-bd16-618560a2ac2a

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_2d.hex_e1.Thm_GlobalTheory_Reg_CellChart_exists_away_fac
import Theorems.hex_4d.hex_05.Thm_GlobalTheory_Reg_CellChart_minor_map
import Theorems.hex_a4.hex_56.Thm_GlobalTheory_Reg_CellChart_minor_iff
import Theorems.hex_92.hex_06.Thm_GlobalTheory_Reg_CellChart_reframe_unique
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Reg_CellChart_algHom_eq_of_point
import Theorems.hex_38.hex_60.Thm_GlobalTheory_Reg_CellChart_reframe_pt
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_Reg_CellChart_catches
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_Reg_CellChart_point_eq
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_df.hex_ff.Thm_Formalism_L2_Pj_frMap_cancel
import Theorems.hex_44.hex_a0.Thm_Formalism_L2_Pj_spMap_comp_ring
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_db.hex_54.Thm_GlobalTheory_T_isTriangularReframe_exists_and_unique
import Theorems.hex_14.hex_08.Thm_GlobalTheory_T_triangularReframe_comp_baseChange_borel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (bc : FrBC Xo c) {A : Type} [CommRing A] [Algebra c.F A] {yA : FrPt Xo c A}
  (σ : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ))) {R : Type} [CommRing R] [Algebra c.F R]
  (q : MvPolynomial (FlagVar Dw) A ≃ₐ[c.F] R) {y₀ y : FrPt Xo c R}
variable {j : Sp A ⟶ Xo.XF c} [IsOpenImmersion j] (hj : j ≫ pullback.snd _ _ = spMap (algebraMap c.F A))
  (hA : yA.x = j ≫ pullback.fst _ _)
include bc hj hA
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (h₀ : FrMap (cst q) yA y₀) (hy : Reframe (cellM σ fun v => q (MvPolynomial.X v)) y₀ y)
    (S L : Type) [CommRing S] [Algebra c.F S] [Field L] [Algebra c.F L] (χ : S →ₐ[c.F] L) (w : FrPt Xo c S)
    (wL : FrPt Xo c L) (hw : FrMap χ w wL)
    (hc : ∃ (ψ : R →ₐ[c.F] L) (z : FrPt Xo c L) (t' : Ix Dw → Lˣ), FrMap ψ y z ∧ FrBor t' z wL) :
    ∃ g : S, χ g ≠ 0 ∧ ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (lam : S →ₐ[c.F] S'), IsUnit (lam g) →
      ∀ w' : FrPt Xo c S', FrMap lam w w' →
        ∃ (ψ : R →ₐ[c.F] S') (z : FrPt Xo c S') (t' : Ix Dw → S'ˣ), FrMap ψ y z ∧ FrBor t' z w' := by
  obtain ⟨ψ, z, t, hz, ht⟩ := hc
  let W : Sp S ⟶ Xo.XF c := pullback.lift w.x (spMap (algebraMap c.F S)) (by
    rw [w.x_over, spMap_comp_ring]; rfl)
  have hW1 : W ≫ pullback.fst _ _ = w.x := pullback.lift_fst _ _ _
  have hW2 : W ≫ pullback.snd _ _ = spMap (algebraMap c.F S) := pullback.lift_snd _ _ _
  have hL : wL.x = spMap (ψ.comp (cst q)).toRingHom ≫ j ≫ pullback.fst _ _ := by
    rw [ht.1, point_eq σ q hA h₀ hy hz]
  obtain ⟨g₁, hg₁, f₁, hf₁⟩ := exists_away_fac (pullback.snd _ _) j hj W hW2 χ.toRingHom (ψ.comp (cst q)).toRingHom (by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hW1, ← hL, hw.1]
    · rw [Category.assoc, Category.assoc, hW2, hj, spMap_comp_ring, spMap_comp_ring]
      exact congrArg spMap (χ.comp_algebraMap.trans (ψ.comp (cst q)).comp_algebraMap.symm))
  let S₁ := Localization.Away g₁
  let i₁ : S →ₐ[c.F] S₁ := IsScalarTower.toAlgHom c.F S S₁
  have ext : ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (lam : S →ₐ[c.F] S'), IsUnit (lam g₁) →
      ∃ ν : S₁ →ₐ[c.F] S', ν.comp i₁ = lam := fun S' _ _ lam hu =>
    ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g₁) (f := lam) (by
      rintro ⟨_, n, rfl⟩
      simpa using hu.pow n), by ext a; simp [i₁]⟩
  obtain ⟨w₁, hw₁⟩ := bc _ _ i₁ w
  obtain ⟨z₁, hz₁⟩ := bc _ _ f₁ yA
  have hx₁ : w₁.x = z₁.x := by
    rw [hw₁.1, hz₁.1, hA, ← Category.assoc, hf₁, Category.assoc, hW1]; rfl
  obtain ⟨G, ⟨_, hG⟩, _⟩ := (GlobalTheory.T.isTriangularReframe_exists_and_unique E H Dw l Xo c S₁ z₁).2 w₁ hx₁
  have base : ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (ν : S₁ →ₐ[c.F] S') (z' w' : FrPt Xo c S'),
      FrMap (ν.comp f₁) yA z' → FrMap (ν.comp i₁) w w' → Reframe (fun τ => (G τ).map ν) z' w' :=
    fun S' _ _ ν z' w' h1 h2 => (GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c S₁).2.1 S' ν _ _ _ _ _ hG
      (frMap_cancel _ _ _ _ _ _ _ _ hz₁ h1) (frMap_cancel _ _ _ _ _ _ _ _ hw₁ h2)
  obtain ⟨χ₁, hχ₁⟩ := ext L χ (IsUnit.mk0 _ hg₁)
  obtain ⟨z₀, hz₀⟩ := bc _ _ (χ₁.comp f₁) yA
  have hGL := base L χ₁ z₀ wL hz₀ (hχ₁ ▸ hw)
  have he : χ₁.comp f₁ = ψ.comp (cst q) :=
    algHom_eq_of_point j hj _ _ (by rw [← hL, hGL.1, hz₀.1, hA])
  obtain ⟨b, hb, hbz⟩ := ((GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c L).2.2 z wL).1 ⟨t, ht⟩
  have hmin := (minor_iff σ _).2 ⟨_, b, hb, reframe_unique hGL
    ((GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c L).1 _ _ _ _ _ (reframe_pt σ q h₀ hy (he ▸ hz₀) hz) hbz)⟩
  obtain ⟨n, g₂, hg₂⟩ := IsLocalization.Away.surj g₁ (∏ k, minor σ G k)
  have hval : ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (ν : S₁ →ₐ[c.F] S'),
      (ν.comp i₁) g₂ = (∏ k, minor σ (fun τ => (G τ).map ν) k) * (ν.comp i₁) g₁ ^ n := by
    intro S' _ _ ν
    have := congrArg ν hg₂
    rw [map_mul, map_prod, map_pow] at this
    simp only [minor_map]
    exact this.symm
  refine ⟨g₁ * g₂, ?_, fun S' _ _ lam hu w' hw' => ?_⟩
  · rw [map_mul]
    refine mul_ne_zero hg₁ ?_
    rw [← hχ₁, hval, hχ₁]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hmin k).ne_zero) (pow_ne_zero _ hg₁)
  · rw [map_mul] at hu
    obtain ⟨ν, hν⟩ := ext S' lam (isUnit_of_mul_isUnit_left hu)
    have hu2 := isUnit_of_mul_isUnit_right hu
    rw [← hν, hval] at hu2
    obtain ⟨x, b', hb', hx⟩ := (minor_iff σ (fun τ => (G τ).map ν)).1 fun k =>
      IsUnit.prod_iff.1 (isUnit_of_mul_isUnit_left hu2) k (Finset.mem_univ _)
    obtain ⟨z', hz'⟩ := bc _ _ (ν.comp f₁) yA
    have hr := base S' ν z' w' hz' (hν ▸ hw')
    rw [funext hx] at hr
    exact catches bc σ q h₀ hy _ z' w' x b' hz' hb' hr
end GlobalTheory.Reg.CellChart
