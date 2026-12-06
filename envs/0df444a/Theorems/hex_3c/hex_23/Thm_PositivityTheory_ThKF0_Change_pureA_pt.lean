-- Prove2me | Theorems.hex_3c.hex_23.Thm_PositivityTheory_ThKF0_Change_pureA_pt
-- name    : PositivityTheory.ThKF0.Change.pureA_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:07:40.851646+00:00
-- url     : https://prove2.me/theorems/3c23af5c-ce61-59fa-a2ef-f6ac6e2055f7
-- title:
--   Change: pure A pt
-- statement:
--   The Change construction uses the pure A pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvChange.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvChange.lean#L43-L45

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvLine
import Definitions.hex_35.hex_ec.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DqStmt
import Definitions.hex_20.hex_21.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MCSpan
import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Theorems.hex_7f.hex_dd.Thm_PositivityTheory_ThKF0_Lib_pureA_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Change
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKF0.Change.pureA_pt {κ : Type} (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (g : (κ → Af F) → ℂ)
    (x : κ → mixedEmbedding.mixedSpace F) (y : κ → Af F) : pureA F f g (pt x y) = f x * g y := by sorry
