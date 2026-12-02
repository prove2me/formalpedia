-- Prove2me | Theorems.hex_00.hex_54.Thm_LateralTheory_EtaleTrace_PtLift_of
-- name    : LateralTheory.EtaleTrace.PtLift_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:10.153179+00:00
-- url     : https://prove2.me/theorems/0054afdc-8a9b-54f6-9d03-d79f637a7e89
-- title:
--   Etale Trace: Pt Lift of
-- statement:
--   The Etale Trace construction uses the Pt Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L87-L98

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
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
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.PtLift_of (hC : PtCov) : PtLift := by sorry
