-- Prove2me | Theorems.hex_3c.hex_67.Thm_Gp91_GlobalTheory_TensExists_n1_eZ_eq_card
-- name    : Gp91.GlobalTheory.TensExists.n1_eZ_eq_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:01:32.768156+00:00
-- url     : https://prove2.me/theorems/3c67b0e7-df5d-5a68-adbb-01f51869b0a4
-- title:
--   Tens Exists: n1 e Z eq card
-- statement:
--   The Tens Exists construction uses the n1 e Z eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/PieriTensorDecomposition.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/PieriTensorDecomposition.lean#L34-L38

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_cd.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGapsStatement
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_e0.hex_bb.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParametersStatement
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRepStatement
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_6d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRepStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_68.hex_91.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecomposition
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
open Gp91.GlobalTheory Gp91.GlobalTheory.TensExists

theorem Gp91.GlobalTheory.TensExists.n1_eZ_eq_card {n : ℕ} (I : Finset (Fin n)) : n1 (eZ I) = I.card := by sorry
