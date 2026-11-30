-- Prove2me | Theorems.hex_38.hex_a8.Thm_GlobalTheory_DoubledFlag_sum_eq_dimN_and_layerProd_eq
-- name    : GlobalTheory.DoubledFlag.sum_eq_dimN_and_layerProd_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:03:43.42022+00:00
-- url     : https://prove2.me/theorems/38a84599-ac4c-4653-a734-3036d07bf9f2
-- title:
--   Doubled Flag: sum eq dim N and layer Prod eq
-- statement:
--   The Doubled Flag construction uses the sum eq dim N and layer Prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DoubledFlagSumEqUnipotentDimAndLayerProd.lean#L22-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DoubledFlagSumEqUnipotentDimAndLayerProd.lean#L22-L132

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_8d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.DoubledFlag
open MeasureTheory NumberField Matrix Finset

theorem GlobalTheory.DoubledFlag.sum_eq_dimN_and_layerProd_eq : ∀ (n a : ℕ) (j : Fin a → ℕ) (D : ℕ → ℝ) (ν : ℕ → ℕ), (∀ i, 1 ≤ j i) → (∀ s, 0 < D s) → D 0 = 1 → ν 0 = 0 → (∀ i : Fin a, ν (i + 1) = ν i + j i) → 2 * ν a ≤ n → (∀ s, s ≤ a → D (2 * a + 1 - s) = D s ∧ ν (2 * a + 1 - s) + ν s = n) → ∑ s ∈ Finset.range (2 * a + 1), (ν (s + 1) - ν s) * ν s = _root_.GlobalTheory.FlagMeas.dimN n j ∧ _root_.GlobalTheory.Count.layerProd n 1 j (fun i : Fin a => (D (i + 1) / D i) ^ (-(1 : ℝ) / j i)) id = (∏ s ∈ Finset.range (2 * a + 1), D s ^ ν (s + 1) / D (s + 1) ^ ν s)⁻¹ := by sorry
