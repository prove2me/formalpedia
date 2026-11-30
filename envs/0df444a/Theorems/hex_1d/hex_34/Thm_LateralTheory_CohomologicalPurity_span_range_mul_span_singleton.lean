-- Prove2me | Theorems.hex_1d.hex_34.Thm_LateralTheory_CohomologicalPurity_span_range_mul_span_singleton
-- name    : LateralTheory.CohomologicalPurity.span_range_mul_span_singleton
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:49.0163+00:00
-- url     : https://prove2.me/theorems/1d3498d4-78ee-4699-a20f-b638f1868b1c
-- title:
--   Cohomological Purity: span range mul span singleton
-- statement:
--   The Cohomological Purity construction uses the span range mul span singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContLocKnxPf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContLocKnxPf.lean#L8-L11

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_c8.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_OffContLocKnxPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.span_range_mul_span_singleton {A : Type} [CommRing A] {r : ℕ} (x : Fin r → A) (f : A) :
    Ideal.span (Set.range x) * Ideal.span {f} = Ideal.span (Set.range (fun k => x k * f)) := by sorry
