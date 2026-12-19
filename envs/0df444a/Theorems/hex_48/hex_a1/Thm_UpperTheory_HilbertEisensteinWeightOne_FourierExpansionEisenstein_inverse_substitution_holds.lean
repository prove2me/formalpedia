-- Prove2me | Theorems.hex_48.hex_a1.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_inverse_substitution_holds
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.inverse_substitution_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:57:03.065426+00:00
-- url     : https://prove2.me/theorems/48a11e0e-ac47-5cd4-8c9a-a12a685e9ba1
-- title:
--   Fourier Expansion Eisenstein: inverse substitution holds
-- statement:
--   The Fourier Expansion Eisenstein construction uses the inverse substitution holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/InverseSubstitutionHolds.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/InverseSubstitutionHolds.lean#L10-L12

import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_fa.hex_35.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SecondCountableTopologyUnits
import Definitions.hex_04.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_InverseSubstitutionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.inverse_substitution_holds : InvSubst := by sorry
