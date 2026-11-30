-- Prove2me | Theorems.hex_22.hex_11.Thm_Gp91_GlobalTheory_TensorKFinite_smMap_zero
-- name    : Gp91.GlobalTheory.TensorKFinite.smMap_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:44:40.638127+00:00
-- url     : https://prove2.me/theorems/2211541a-7639-5628-9247-08a8d2480788
-- title:
--   Tensor KFinite: sm Map zero
-- statement:
--   The Tensor KFinite construction uses the sm Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorRawOfFrep.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorRawOfFrep.lean#L23-L25

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_36.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_51.hex_72.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorRawOfFrep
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
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.TensorKFinite
variable {k r : ℕ} {ι : Type} [Fintype ι]

theorem Gp91.GlobalTheory.TensorKFinite.smMap_zero {R R' : Rep k r} {T : R.H → R'.H} (hT : SmMap R R' T) : T 0 = 0 := by sorry
