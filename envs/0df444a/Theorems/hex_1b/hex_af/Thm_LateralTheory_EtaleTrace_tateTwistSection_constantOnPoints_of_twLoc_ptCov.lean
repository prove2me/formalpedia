-- Prove2me | Theorems.hex_1b.hex_af.Thm_LateralTheory_EtaleTrace_tateTwistSection_constantOnPoints_of_twLoc_ptCov
-- name    : LateralTheory.EtaleTrace.tateTwistSection_constantOnPoints_of_twLoc_ptCov
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:12.155287+00:00
-- url     : https://prove2.me/theorems/1bafbb76-9722-5fc1-b181-1bef506d673b
-- title:
--   Etale Trace: tate Twist Section constant On Points of tw Loc pt Cov
-- statement:
--   The Etale Trace construction uses the tate Twist Section constant On Points of tw Loc pt Cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L160-L161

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

theorem LateralTheory.EtaleTrace.tateTwistSection_constantOnPoints_of_twLoc_ptCov (hT : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hC : PtCov) : EtaleTateTwistSectionConstantOnPointsOfConnectedProper := by sorry
