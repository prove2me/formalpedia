-- Prove2me | solution 1 for Formalism.IndefR.Obj.SlopeGeometry.evL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:02.274136+00:00
-- url     : https://prove2.me/submissions/91d21634-8e7e-4805-bb7e-605767ad8072

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
variable {Xo c}
namespace Formalism.IndefR.Obj.SlopeGeometry
theorem _root_.solution (h : GenFrEx Xo c) (Z : Comp Xo c) (f : Rul Xo c) : evL h Z f = evC h Z f := rfl
end Formalism.IndefR.Obj.SlopeGeometry
