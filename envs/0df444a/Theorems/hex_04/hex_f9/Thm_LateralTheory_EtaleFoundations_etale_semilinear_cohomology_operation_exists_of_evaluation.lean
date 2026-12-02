-- Prove2me | Theorems.hex_04.hex_f9.Thm_LateralTheory_EtaleFoundations_etale_semilinear_cohomology_operation_exists_of_evaluation
-- name    : LateralTheory.EtaleFoundations.etale_semilinear_cohomology_operation_exists_of_evaluation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:14:25.958122+00:00
-- url     : https://prove2.me/theorems/04f90966-e310-5927-a576-bead7ac882c6
-- title:
--   Etale Foundations: etale semilinear cohomology operation exists of evaluation
-- statement:
--   The Etale Foundations construction uses the etale semilinear cohomology operation exists of evaluation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSemilinearCohomologyOperationExistsOfEvalua.lean#L113-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSemilinearCohomologyOperationExistsOfEvalua.lean#L113-L123

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapOnClasses
import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.OpPf

theorem LateralTheory.EtaleFoundations.etale_semilinear_cohomology_operation_exists_of_evaluation (hB : LateralTheory.EtaleFoundations.pp_ev_basic) (hM : LateralTheory.EtaleFoundations.pp_ev_mk)
    (hD : LateralTheory.EtaleFoundations.pp_ev_delta) : LateralTheory.EtaleFoundations.EtaleCochainSemilinearMapOnClasses := by sorry
