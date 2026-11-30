-- Prove2me | solution 1 for GlobalTheory.ArcQ.inBC_iff_isBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:44.54879+00:00
-- url     : https://prove2.me/submissions/d623f89f-a4eb-4b2a-aefa-60482db584dc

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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {b : O →+* A}
namespace GlobalTheory.ArcQ
theorem _root_.solution (f : A →+* A') (a : ArcIn Dw l β A b) (a' : ArcIn Dw l β A' (f.comp b))
    (p : Out.IsPullDeg f a.D₀ a'.D₀) : InBC f a a' p ↔ GlobalTheory.ArcPull.IsBC f a a' p := by
  constructor
  · rintro ⟨-, hs, hb, ha, he, heA⟩
    exact ⟨hs, hb, ha, he, heA⟩
  · rintro ⟨hs, hb, ha, he, heA⟩
    exact ⟨rfl, hs, hb, ha, he, heA⟩
end GlobalTheory.ArcQ
