-- Prove2me | Theorems.hex_04.hex_8d.Thm_GlobalTheory_UnrTate_integral_indicator_shells_eq_prod
-- name    : GlobalTheory.UnrTate.integral_indicator_shells_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:56.408555+00:00
-- url     : https://prove2.me/theorems/048d8e9b-1392-54a9-ad40-94e22ee96414
-- title:
--   Unr Tate: integral indicator shells eq prod
-- statement:
--   The Unr Tate construction uses the integral indicator shells eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralIndicatorGeometric.lean#L57-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralIndicatorGeometric.lean#L57-L93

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

theorem GlobalTheory.UnrTate.integral_indicator_shells_eq_prod : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] {ι : Type} [Fintype ι] (o : G →* Multiplicative (ι → ℤ)), Function.Surjective o → MeasurableSet {g : G | o g = 1} → μ {g : G | o g = 1} = 1 → ∀ (a : ι → ℂ), (∀ i, a i ≠ 0) → (∀ i, ‖a i‖ < 1) → ∀ c : ι → ℤ, ∫ g, Set.indicator {g : G | ∀ i, c i ≤ Multiplicative.toAdd (o g) i} (fun g => ∏ i, a i ^ Multiplicative.toAdd (o g) i) g ∂μ = ∏ i, a i ^ c i / (1 - a i) := by sorry
