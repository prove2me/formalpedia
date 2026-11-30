-- Prove2me | Theorems.hex_0a.hex_bf.Thm_LateralTheory_CohomologicalPurity_OffContLoc_of
-- name    : LateralTheory.CohomologicalPurity.OffContLoc_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:45.635436+00:00
-- url     : https://prove2.me/theorems/0abfe0a0-9604-5adb-b42d-e482d962ef54
-- title:
--   Cohomological Purity: Off Cont Loc of
-- statement:
--   The Cohomological Purity construction uses the Off Cont Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContLocKnxPf.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContLocKnxPf.lean#L13-L16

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

theorem LateralTheory.CohomologicalPurity.OffContLoc_of : OffContLoc := by sorry
