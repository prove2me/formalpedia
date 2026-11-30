-- Prove2me | Theorems.hex_3b.hex_1b.Thm_GlobalTheory_EtC_SuppRes_loc_all
-- name    : GlobalTheory.EtC.SuppRes.loc_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:42.259736+00:00
-- url     : https://prove2.me/theorems/3b1baffb-ed79-5722-bdca-4dfa68d1448c
-- title:
--   Supp Res: loc all
-- statement:
--   The Supp Res construction uses the loc all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedSectionsTateTwistResolution.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedSectionsTateTwistResolution.lean#L20-L21

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_e6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexQuasiIsoIffSections
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_ac.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedSectionsTateTwistResolution
import Theorems.hex_3e.hex_25.Thm_GlobalTheory_TwSec_loc_all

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppRes
open ClsSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.SuppRes.loc_all {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P := by sorry
