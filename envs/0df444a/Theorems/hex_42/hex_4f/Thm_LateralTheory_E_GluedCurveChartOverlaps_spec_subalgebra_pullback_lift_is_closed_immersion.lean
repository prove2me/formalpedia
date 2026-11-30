-- Prove2me | Theorems.hex_42.hex_4f.Thm_LateralTheory_E_GluedCurveChartOverlaps_spec_subalgebra_pullback_lift_is_closed_immersion
-- name    : LateralTheory.E.GluedCurveChartOverlaps.spec_subalgebra_pullback_lift_is_closed_immersion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:03:28.665286+00:00
-- url     : https://prove2.me/theorems/424f14f6-ce7d-525c-b6d3-53c4a80420ff
-- title:
--   Glued Curve Chart Overlaps: spec subalgebra pullback lift is closed immersion
-- statement:
--   The Glued Curve Chart Overlaps construction uses the spec subalgebra pullback lift is closed immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecSubalgebraPullbackLiftIsClosedImmersion.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecSubalgebraPullbackLiftIsClosedImmersion.lean#L24-L39

import Definitions.hex_16.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpecGenClosed
import Definitions.hex_c9.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_SpecSubalgebraPullbackLiftIsClosedImmersion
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
open LateralTheory LateralTheory.E LateralTheory.E.GluedCurveChartOverlaps

theorem LateralTheory.E.GluedCurveChartOverlaps.spec_subalgebra_pullback_lift_is_closed_immersion : LeafSpecGenClosed := by sorry
