-- Prove2me | Theorems.hex_1c.hex_b4.Thm_LateralTheory_E_GluedCurveChartOverlaps_prod_surj
-- name    : LateralTheory.E.GluedCurveChartOverlaps.prod_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:03:26.603793+00:00
-- url     : https://prove2.me/theorems/1cb4a4b5-1124-5557-854b-aeb42294db70
-- title:
--   Glued Curve Chart Overlaps: prod surj
-- statement:
--   The Glued Curve Chart Overlaps construction uses the prod surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecSubalgebraPullbackLiftIsClosedImmersion.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecSubalgebraPullbackLiftIsClosedImmersion.lean#L8-L22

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

theorem LateralTheory.E.GluedCurveChartOverlaps.prod_surj {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (A B D : Subalgebra Ω L)
    (hA : A ≤ D) (hB : B ≤ D) (hD : D ≤ Algebra.adjoin Ω ((A : Set L) ∪ B)) :
    Function.Surjective (Algebra.TensorProduct.productMap (Subalgebra.inclusion hA) (Subalgebra.inclusion hB)) := by sorry
