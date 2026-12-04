-- Prove2me | Theorems.hex_33.hex_cf.Thm_PositivityTheory_ThKEst_W_acts_schr
-- name    : PositivityTheory.ThKEst.W.acts_schr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:53:15.545701+00:00
-- url     : https://prove2.me/theorems/33cfc343-46e1-59e8-b385-56ee078c5227
-- title:
--   W: acts schr
-- statement:
--   The W construction uses the acts schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/HermitianFormDetNeZero.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/HermitianFormDetNeZero.lean#L55-L57

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_19.hex_cb.Def_Development_WeilBound_ThetaLifts_FrameEstimates_RankIffRight
import Definitions.hex_cf.hex_be.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HermitianFormDetNeZero
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {v : Pl F}

theorem PositivityTheory.ThKEst.W.acts_schr (ψ : AddChar (AF F) ℂ) {w : (κ → AF F) × (κ → AF F)} (hw : ep v • w = w) (φ : (κ → Fv F v) → ℂ) :
    Acts (evFin F v) (schr ψ w) φ (schr (psv v ψ) (evP v w) φ) := by sorry
