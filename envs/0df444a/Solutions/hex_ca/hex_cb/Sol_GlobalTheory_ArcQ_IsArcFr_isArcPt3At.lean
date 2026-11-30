-- Prove2me | solution 1 for GlobalTheory.ArcQ.IsArcFr.isArcPt3At
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:53:40.418848+00:00
-- url     : https://prove2.me/submissions/8bfc727e-671b-4674-93f9-0071cf3a1e01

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
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam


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
    {e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K)} {th : a.D₀.P.L.Sec}
    {y : FrPt Xo c (ArcS Dw K)} (h : IsArcFr W e th (arcι Dw K) y) (hth : ∃ j, th.f j ≠ 0) :
    IsArcPt3At Y a χ W y th := by
  obtain ⟨-, t', m1, m2, φ, -, -, -, hφ0, hφ, -, θ, w1, w2, σ', s1, θ2, hΘ, hr1, hr2, hi1, hi2, hps, hs⟩ := h
  obtain ⟨σ, fam, θ', hexp, hcoh, hσ, hθ⟩ := hΘ
  exact ⟨σ, fam, θ', θ, hth, hexp, hcoh, hσ, hθ, t', m1, m2, w1, w2, σ', s1, θ2, ⟨φ, hφ0, hφ⟩,
    hr1, hr2, hi1, hi2, hps, hs⟩
end IsArcFr
end GlobalTheory.ArcQ
