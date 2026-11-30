-- Prove2me | solution 1 for LateralTheory.E.GluedCurveSeparated.LeafGlueSep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:14:06.615142+00:00
-- url     : https://prove2.me/submissions/cdabcf55-48a5-4560-9d74-009384258b3d

import Definitions.hex_c9.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_SpecSubalgebraPullbackLiftIsClosedImmersion
import Definitions.hex_69.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_GluedCurveChartOverlapIsPullback
import Theorems.hex_e1.hex_4b.Thm_LateralTheory_E_GluedCurveChartOverlaps_glued_curve_chart_overlap_is_pullback
import Theorems.hex_81.hex_16.Thm_LateralTheory_E_GluedCurveChartOverlaps_LeafGlueSep_of
import Theorems.hex_42.hex_4f.Thm_LateralTheory_E_GluedCurveChartOverlaps_spec_subalgebra_pullback_lift_is_closed_immersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.GluedCurveSeparated
namespace LateralTheory.E.GluedCurveSeparated
theorem _root_.solution : LateralTheory.E.LeafGlueIsProperPf.LeafGlueSep :=
  LateralTheory.E.GluedCurveChartOverlaps.LeafGlueSep_of LateralTheory.E.GluedCurveChartOverlaps.glued_curve_chart_overlap_is_pullback
    LateralTheory.E.GluedCurveChartOverlaps.spec_subalgebra_pullback_lift_is_closed_immersion
end LateralTheory.E.GluedCurveSeparated
