-- Prove2me | Theorems.hex_42.hex_91.Thm_UpperTheory_Cb_etale_stalk_cohomology_strictHenselian_continuity_SlopeTestRemainingChoices_main
-- name    : UpperTheory.Cb.etale_stalk_cohomology_strictHenselian_continuity.SlopeTestRemainingChoices.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:44.43107+00:00
-- url     : https://prove2.me/theorems/429155f3-de6b-5894-815d-0fac82da7046
-- title:
--   Slope Test Remaining Choices: main
-- statement:
--   The Slope Test Remaining Choices construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleStalkCohomologyStrictHenselianContinuity.lean#L153-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleStalkCohomologyStrictHenselianContinuity.lean#L153-L229

import Mathlib
import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_e0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeqExact
import Definitions.hex_bb.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfNat
import Definitions.hex_55.hex_17.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsClosedFiberColimitPresentation
import Definitions.hex_eb.hex_68.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleStalkCohomologyStrictHenselianContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVanBPf LateralTheory.E.LeafVanBStalkPf
open UpperTheory UpperTheory.Cb UpperTheory.Cb.etale_stalk_cohomology_strictHenselian_continuity UpperTheory.Cb.etale_stalk_cohomology_strictHenselian_continuity.SlopeTestRemainingChoices

theorem UpperTheory.Cb.etale_stalk_cohomology_strictHenselian_continuity.SlopeTestRemainingChoices.main : LateralTheory.E.LeafVanBStalkPf.LeafSHCont := by sorry
