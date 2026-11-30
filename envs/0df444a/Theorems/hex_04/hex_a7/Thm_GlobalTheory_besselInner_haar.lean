-- Prove2me | Theorems.hex_04.hex_a7.Thm_GlobalTheory_besselInner_haar
-- name    : GlobalTheory.besselInner_haar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:43.993756+00:00
-- url     : https://prove2.me/theorems/04a76e30-8d31-5d6a-bd29-d935713fb000
-- title:
--   Global Theory: bessel Inner haar
-- statement:
--   The Global Theory construction uses the bessel Inner haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSettingGapBoundDual.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSettingGapBoundDual.lean#L18-L20

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_16.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalPropertiesStatement
import Definitions.hex_3a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupParameterMeasurePreservingStatement
import Definitions.hex_a7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayThresholdsOfSpectralGapConditionStatement
import Definitions.hex_74.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPair
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_19.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapBoundDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.besselInner_haar {k r : ℕ} {U : Set (Mx k r)} {μ : Measure (Formalism.QuantumDeterminants.Mt k r)} (h : B.IsHaarOn U μ) :
    PI.BesselPeriodGGP.IsHaarOn U μ := by sorry
