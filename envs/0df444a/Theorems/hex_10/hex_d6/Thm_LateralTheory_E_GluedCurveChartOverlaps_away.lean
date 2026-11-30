-- Prove2me | Theorems.hex_10.hex_d6.Thm_LateralTheory_E_GluedCurveChartOverlaps_away
-- name    : LateralTheory.E.GluedCurveChartOverlaps.away
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:53.749565+00:00
-- url     : https://prove2.me/theorems/10d6e638-329a-5d1b-bada-7ba225003c95
-- title:
--   Glued Curve Chart Overlaps: away
-- statement:
--   The Glued Curve Chart Overlaps construction uses the away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluedCurveChartOverlapIsPullback.lean#L28-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluedCurveChartOverlapIsPullback.lean#L28-L50

import Definitions.hex_c9.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_SpecSubalgebraPullbackLiftIsClosedImmersion
import Definitions.hex_69.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_GluedCurveChartOverlapIsPullback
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

theorem LateralTheory.E.GluedCurveChartOverlaps.away {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (B D : Subalgebra Ω L) (hB : B ≤ D) (u : L)
    (hu : u ≠ 0) (huB : u⁻¹ ∈ B) (huD : u ∈ D) (hD : D ≤ Algebra.adjoin Ω ((B : Set L) ∪ {u})) :
    letI : Algebra B D := (Subalgebra.inclusion hB).toRingHom.toAlgebra
    IsLocalization.Away (⟨u⁻¹, huB⟩ : B) D := by sorry
