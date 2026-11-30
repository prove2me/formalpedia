-- Prove2me | solution 1 for GlobalTheory.T.prod_layer_height_quotients_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:28.167444+00:00
-- url     : https://prove2.me/submissions/3938c8e3-9757-4eb8-a290-61a49c9178a1

import Mathlib
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLayerHeightQuotientsEqSq
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_21.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLayerHeightQuotientsEqSqStatement
import Theorems.hex_7d.hex_a4.Thm_GlobalTheory_HtProd_htProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n f a : ℕ) (j : Fin a → ℕ) (r : ℕ → ℕ) (τ : Fin a → ℝ) (h : ℕ → ℝ), (∀ i : Fin a, r i = j i ∧ r (2 * a - i) = j i) → r a = n - 2 * ∑ i, j i → (∀ b, 2 * a + 1 ≤ b → r b = 0) → (∀ i : Fin a, 0 < τ i ∧ h i = τ i ^ (2 * f * j i) ∧ h (2 * a - i) = (τ i ^ (2 * f * j i))⁻¹) → h a = 1 → (∀ b, 2 * a + 1 ≤ b → h b = 1) → ∏ c ∈ Finset.range (2 * a + 1), ∏ b ∈ Finset.range (2 * a + 1), h b ^ r (b + c + 1) / h (b + c + 1) ^ r b = layerProd n f j τ id ^ 2 := by
  first | exact @GlobalTheory.HtProd.htProd | exact GlobalTheory.HtProd.htProd | (intros; apply GlobalTheory.HtProd.htProd <;> assumption)
end _root_.GlobalTheory.T
