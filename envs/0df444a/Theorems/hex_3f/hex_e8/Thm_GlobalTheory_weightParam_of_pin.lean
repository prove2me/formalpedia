-- Prove2me | Theorems.hex_3f.hex_e8.Thm_GlobalTheory_weightParam_of_pin
-- name    : GlobalTheory.weightParam_of_pin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:38:18.031744+00:00
-- url     : https://prove2.me/theorems/3fe8df2e-c84b-5485-9bfc-c3ac88af5727
-- title:
--   Global Theory: weight Param of pin
-- statement:
--   The Global Theory construction uses the weight Param of pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightParameter.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightParameter.lean#L16-L18

import Mathlib
import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_e1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfinityTypeEtaTildeAtCmTypeEmbeddingsEqHalfStatement
import Definitions.hex_cd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfinitesimalWeightOfDualStatement
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightInfinitesimalCharacterParamOfLevelCompatibStatement
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightParameter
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.NPin GlobalTheory.NFacts
open GlobalTheory

theorem GlobalTheory.weightParam_of_pin : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary.WeightParam D := by sorry
