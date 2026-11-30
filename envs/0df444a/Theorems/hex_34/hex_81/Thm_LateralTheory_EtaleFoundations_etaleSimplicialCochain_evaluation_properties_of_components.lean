-- Prove2me | Theorems.hex_34.hex_81.Thm_LateralTheory_EtaleFoundations_etaleSimplicialCochain_evaluation_properties_of_components
-- name    : LateralTheory.EtaleFoundations.etaleSimplicialCochain_evaluation_properties_of_components
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:44.961045+00:00
-- url     : https://prove2.me/theorems/3481b1ff-6c5e-5013-9c81-a35af5105e0f
-- title:
--   Etale Foundations: etale Simplicial Cochain evaluation properties of components
-- statement:
--   The Etale Foundations construction uses the etale Simplicial Cochain evaluation properties of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainEvaluationPrecompSpaceMap.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainEvaluationPrecompSpaceMap.lean#L105-L107

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_d0.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainEvaluationPrecompSpaceMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etaleSimplicialCochain_evaluation_properties_of_components : EtaleSimplicialCochainEvaluationProperties := by sorry
