-- Prove2me | Theorems.hex_1f.hex_d3.Thm_CompanionTheory_RgDs_upqExists_of
-- name    : CompanionTheory.RgDs.upqExists_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:34:31.832748+00:00
-- url     : https://prove2.me/theorems/1fd315c5-7d51-5fb7-9c79-a076515052a9
-- title:
--   Rg Ds: upq Exists of
-- statement:
--   The Rg Ds construction uses the upq Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/CoverExistsOf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/CoverExistsOf.lean#L16-L17

import Definitions.hex_81.hex_47.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_Development
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Definitions.hex_09.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfHasParamCoverStatement
import Definitions.hex_c5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverDiscreteSeriesUnitarilyEquivOfSameParamStatement
import Definitions.hex_b1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroupStatement
import Definitions.hex_48.hex_da.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_CoverExistsOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgDs
open Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.CoverDS GlobalTheory.Dec

theorem CompanionTheory.RgDs.upqExists_of (hE : DSExists) : GlobalTheory.Published.DiscreteSeriesUpqExists := by sorry
