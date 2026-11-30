-- Prove2me | solution 1 for GlobalTheory.ArcQ.IsArcFr.isFramedPoint_changed_by_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:30.57472+00:00
-- url     : https://prove2.me/submissions/1b11193c-eb1e-4aca-a7e8-c944e6a936dc

import Mathlib
import Definitions.hex_f3.hex_50.Def_Formalism_LocalToGlobal_ProjectiveLattices_SectionOfLineBundleOne
import Definitions.hex_93.hex_bd.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieArcSt
import Definitions.hex_78.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_FunDef
import Definitions.hex_d0.hex_c6.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcSPin
import Definitions.hex_fe.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidArc
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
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
noncomputable section
open GlobalTheory GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {K₁ : Type} [Field K₁] [Algebra c.F K₁] [Algebra c.F (ArcS Dw K₁)]
variable {Y : Model Xo c β} {K : Type} [Field K] {b : O →+* K} {a : ArcIn Dw l β K b} {χ : Sp (PowerSeries K) ⟶ Y.X}
namespace GlobalTheory.ArcQ
namespace IsArcFr
theorem _root_.solution [Algebra c.F K] [Algebra c.F (ArcS Dw K)] {W : Wit Y a χ}
    {e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K)} {th : a.D₀.P.L.Sec} {ζ : ArcS Dw K}
    {y₀ y : FrPt Xo c (ArcS Dw K)} (h : IsArcFr W e th (arcι Dw K) y₀) (hc : GlobalTheory.Frames.FrChg (letM Dw K) ζ y₀ y)
    (hb : χ ≫ Y.s = spMap (PowerSeries.C (R := K)) ≫ spMap b) :
    IsArcPointPowerSeries Y a χ W e y := by
  obtain ⟨z, _t', m1, m2, φ, hzj, hzx, -, hφ0, hφ, hvec, -⟩ := h
  obtain ⟨hx, hcomb, -⟩ := hc
  choose v u' hL hu1 hu2 _hu3 using hvec
  refine ⟨hb, ⟨z, hzj, hzx.trans hx.symm⟩, v, hL, fun τ i => ⟨y₀.u τ, fun k => ⟨u' τ k ≫ φ, ?_, ?_⟩, ?_⟩⟩
  · rw [Category.assoc, hφ, ← Category.assoc, hu2, Category.assoc]
  · rw [Category.assoc, hφ0, hu1]
  · rw [hx]
    exact hcomb τ i
end IsArcFr
end GlobalTheory.ArcQ
