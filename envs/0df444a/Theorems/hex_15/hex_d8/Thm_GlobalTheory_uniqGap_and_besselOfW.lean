-- Prove2me | Theorems.hex_15.hex_d8.Thm_GlobalTheory_uniqGap_and_besselOfW
-- name    : GlobalTheory.uniqGap_and_besselOfW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:12:27.632322+00:00
-- url     : https://prove2.me/theorems/15d829ea-85d5-5370-986a-11776ea066c0
-- title:
--   Global Theory: uniq Gap and bessel Of W
-- statement:
--   The Global Theory construction uses the uniq Gap and bessel Of W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselMultiplicityOneLargeGapAndWhittakerBessel.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselMultiplicityOneLargeGapAndWhittakerBessel.lean#L9-L10

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_bc.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMultiplicityOneLargeGapAndWhittakerBessel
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
open GlobalTheory

theorem GlobalTheory.uniqGap_and_besselOfW : GlobalTheory.GapIn.UniqGap ∧ Formalism.L2.SG.LocWSOf.BesselOfW := by sorry
