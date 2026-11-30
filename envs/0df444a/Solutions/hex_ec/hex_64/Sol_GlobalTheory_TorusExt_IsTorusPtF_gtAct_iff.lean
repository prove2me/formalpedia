-- Prove2me | solution 1 for GlobalTheory.TorusExt.IsTorusPtF.gtAct_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:29.923146+00:00
-- url     : https://prove2.me/submissions/63417247-d4e0-4d60-9d34-2912192807f3

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_d2.hex_40.Thm_GlobalTheory_TorusExt_IsTorusPtF_gtSmul
import Theorems.hex_04.hex_17.Thm_GlobalTheory_TorusExt_gtAct_iff_eq_gtSmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
include hG
namespace GlobalTheory.TorusExt
namespace IsTorusPtF
theorem _root_.solution {g : GtPtF D F} {t : D.X → F} (h : IsTorusPtF g t) (a : O) (g' : GtPtF D F) :
    GtAct oa a g g' ↔ IsTorusPtF g' fun χ => t (star a • χ) :=
  (gtAct_iff_eq_gtSmul hG oa a g g').trans ⟨fun e => e ▸ h.gtSmul hG oa a, fun e => e.unique (h.gtSmul hG oa a)⟩
end IsTorusPtF
end GlobalTheory.TorusExt
