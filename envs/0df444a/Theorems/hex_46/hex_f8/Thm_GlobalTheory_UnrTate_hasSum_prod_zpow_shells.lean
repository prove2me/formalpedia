-- Prove2me | Theorems.hex_46.hex_f8.Thm_GlobalTheory_UnrTate_hasSum_prod_zpow_shells
-- name    : GlobalTheory.UnrTate.hasSum_prod_zpow_shells
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:58:25.060797+00:00
-- url     : https://prove2.me/theorems/46f870c1-0fef-5140-bc83-97a58662a205
-- title:
--   Unr Tate: has Sum prod zpow shells
-- statement:
--   The Unr Tate construction uses the has Sum prod zpow shells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralIndicatorGeometric.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralIndicatorGeometric.lean#L14-L55

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_f3.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate

theorem GlobalTheory.UnrTate.hasSum_prod_zpow_shells {ι : Type} [Fintype ι] (b : ι → ℂ) (hb0 : ∀ i, b i ≠ 0)
    (hb1 : ∀ i, ‖b i‖ < 1) (c : ι → ℤ) :
    HasSum (Set.indicator {k : ι → ℤ | ∀ i, c i ≤ k i} (fun k => ∏ i, b i ^ k i))
      (∏ i, b i ^ c i / (1 - b i)) := by sorry
