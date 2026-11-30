-- Prove2me | Theorems.hex_28.hex_7d.Thm_LateralTheory_EtaleFoundations_etaleSimplicialCochain_scheme_class_of_evaluation_properties
-- name    : LateralTheory.EtaleFoundations.etaleSimplicialCochain_scheme_class_of_evaluation_properties
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:41:34.179346+00:00
-- url     : https://prove2.me/theorems/287d6317-cb10-5edf-be02-2ed65ff28b13
-- title:
--   Etale Foundations: etale Simplicial Cochain scheme class of evaluation properties
-- statement:
--   The Etale Foundations construction uses the etale Simplicial Cochain scheme class of evaluation properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainExistsFromNaturalSections.lean#L50-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainExistsFromNaturalSections.lean#L50-L108

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e1.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleSchemeGlobalSectionCohomologyClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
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

theorem LateralTheory.EtaleFoundations.etaleSimplicialCochain_scheme_class_of_evaluation_properties (hmk : EtaleSimplicialCochainExistsFromNaturalSections) (hdl : EtaleSimplicialCochainEvaluationDifferentialFormula)
    (hb : EtaleSimplicialCochainEvaluationProperties) (hcob : EtaleSimplicialSchemeCocycleVanishingAtIdIsCoboundary) : EtaleSchemeGlobalSectionCohomologyClass := by sorry
