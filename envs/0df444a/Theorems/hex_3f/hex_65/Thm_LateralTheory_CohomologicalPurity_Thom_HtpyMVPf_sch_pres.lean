-- Prove2me | Theorems.hex_3f.hex_65.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyMVPf_sch_pres
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.sch_pres
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:42.285835+00:00
-- url     : https://prove2.me/theorems/3f6588ae-eb3c-5d76-b4c2-e46688c39e6f
-- title:
--   Htpy MVPf: sch pres
-- statement:
--   The Htpy MVPf construction uses the sch pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyMVPf.lean#L42-L43

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyMVPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.sch_pres : PreservesLimitsOfShape WalkingCospan sch := by sorry
