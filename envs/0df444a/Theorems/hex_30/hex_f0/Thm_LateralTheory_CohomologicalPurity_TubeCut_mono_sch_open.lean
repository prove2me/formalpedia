-- Prove2me | Theorems.hex_30.hex_f0.Thm_LateralTheory_CohomologicalPurity_TubeCut_mono_sch_open
-- name    : LateralTheory.CohomologicalPurity.TubeCut.mono_sch_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:34.108427+00:00
-- url     : https://prove2.me/theorems/30f04882-d550-59e6-8f3e-866f81960dc2
-- title:
--   Tube Cut: mono sch open
-- statement:
--   The Tube Cut construction uses the mono sch open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocExcPf.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocExcPf.lean#L38-L42

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_5c.hex_26.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.mono_sch_open {X : Scheme.{0}} (U : X.Opens) : Mono (sch.map U.ι) := by sorry
