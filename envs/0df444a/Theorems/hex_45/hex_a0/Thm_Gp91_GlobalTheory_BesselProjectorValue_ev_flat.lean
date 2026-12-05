-- Prove2me | Theorems.hex_45.hex_a0.Thm_Gp91_GlobalTheory_BesselProjectorValue_ev_flat
-- name    : Gp91.GlobalTheory.BesselProjectorValue.ev_flat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:50:21.731663+00:00
-- url     : https://prove2.me/theorems/45a0ffbf-3e0c-5600-9b7d-d921a5b462ce
-- title:
--   Bessel Projector Value: ev flat
-- statement:
--   The Bessel Projector Value construction uses the ev flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/DualTensorBesselMoment.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/DualTensorBesselMoment.lean#L37-L54

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_1b.hex_7a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_FrameWConjMatrixUnitsImports
import Definitions.hex_08.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjectorEntryValueUnderLinearFunctionalStatement
import Definitions.hex_e9.hex_f9.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselLieTriangularVanishingStatement
import Definitions.hex_3e.hex_1e.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFrameEntryRelationStatement
import Definitions.hex_8c.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_QuantumDeterminantEigenvalueStatement
import Definitions.hex_bd.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DualTensorCayleyCompatibleStatement
import Definitions.hex_16.hex_e6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothVectorsDiscreteSeriesGlModuleStatement
import Definitions.hex_a1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenvalueOnDualTensorSummandStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_6f.hex_93.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DualTensorBesselMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory
open Gp91.GlobalTheory.BesselProjectorValue

theorem Gp91.GlobalTheory.BesselProjectorValue.ev_flat {k r : ℕ} (R : Rep k r) (f : Fin (2 * r + k + 1) → ℂ) (x : Fin (2 * r + k + 1) → R.H) :
    ev (Formalism.QuantumDeterminants.Hpk k r) R (flat k r f) x = ∑ j, f j • x j := by sorry
