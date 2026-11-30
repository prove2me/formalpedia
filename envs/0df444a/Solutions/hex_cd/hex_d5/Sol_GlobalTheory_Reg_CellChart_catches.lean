-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.catches
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:54:04.373306+00:00
-- url     : https://prove2.me/submissions/9ce59646-01ba-4676-a6dd-bfb1f279646d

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
import Theorems.hex_54.hex_00.Thm_GlobalTheory_Reg_CellChart_isUnit_det_cellM
import Theorems.hex_b1.hex_ec.Thm_GlobalTheory_Reg_CellChart_reframe_cancel
import Theorems.hex_38.hex_60.Thm_GlobalTheory_Reg_CellChart_reframe_pt
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_14.hex_08.Thm_GlobalTheory_T_triangularReframe_comp_baseChange_borel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
include bc
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (h₀ : FrMap (cst q) yA y₀) (hy : Reframe (cellM σ fun v => q (MvPolynomial.X v)) y₀ y)
    {S : Type} [CommRing S] [Algebra c.F S] (f : A →ₐ[c.F] S) (z₀ w : FrPt Xo c S) (x : FlagVar Dw → S)
    (b : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) (hz₀ : FrMap f yA z₀)
    (hb : ∀ τ, (b τ).BlockTriangular id ∧ ∀ i, IsUnit (b τ i i)) (hw : Reframe (fun τ => cellM σ x τ * b τ) z₀ w) :
    ∃ (ψ : R →ₐ[c.F] S) (z : FrPt Xo c S) (t' : Ix Dw → Sˣ), FrMap ψ y z ∧ FrBor t' z w := by
  let ψ : R →ₐ[c.F] S := (MvPolynomial.aevalTower f x).comp q.symm.toAlgHom
  have h1 : ψ.comp (cst q) = f := by
    ext a
    simp [ψ, cst]
  have h2 : (fun v => ψ (q (MvPolynomial.X v))) = x := by
    funext v
    simp [ψ]
  obtain ⟨z, hz⟩ := bc _ _ ψ y
  have h3 := reframe_pt σ q h₀ hy (h1 ▸ hz₀) hz
  rw [h2] at h3
  obtain ⟨t, ht⟩ := ((GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c S).2.2 z w).2 ⟨b, hb, reframe_cancel (isUnit_det_cellM σ x) h3 hw⟩
  exact ⟨ψ, z, t, hz, ht⟩
end GlobalTheory.Reg.CellChart
