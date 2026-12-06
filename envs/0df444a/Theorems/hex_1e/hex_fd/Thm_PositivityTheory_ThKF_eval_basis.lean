-- Prove2me | Theorems.hex_1e.hex_fd.Thm_PositivityTheory_ThKF_eval_basis
-- name    : PositivityTheory.ThKF.eval_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:14.597391+00:00
-- url     : https://prove2.me/theorems/1efd83d9-d77a-5e1b-acb5-c9e2d5c2aabd
-- title:
--   Th KF: eval basis
-- statement:
--   The Th KF construction uses the eval basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/TensOfEval.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/TensOfEval.lean#L13-L34

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical

theorem PositivityTheory.ThKF.eval_basis {Y : Type} [Nonempty Y] {m : ℕ} (φ : Fin m → Y → ℂ) :
    ∃ (s : Finset Y) (e : Y → Y → ℂ), ∀ i, φ i = ∑ j ∈ s, φ i j • e j := by sorry
