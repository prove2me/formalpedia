-- Prove2me | Theorems.hex_2f.hex_77.Thm_GlobalTheory_Count_layerProd_mul_layerProd
-- name    : GlobalTheory.Count.layerProd_mul_layerProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:36:06.726001+00:00
-- url     : https://prove2.me/theorems/2f775de4-9115-59ec-ab98-d577ef099e52
-- title:
--   Count: layer Prod mul layer Prod
-- statement:
--   The Count construction uses the layer Prod mul layer Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LayerProdCountMulDensityLeTwo.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LayerProdCountMulDensityLeTwo.lean#L8-L11

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_f4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerProdCountMulDensityLeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Finset
open GlobalTheory GlobalTheory.Count

theorem GlobalTheory.Count.layerProd_mul_layerProd (n f : ℕ) {a : ℕ} (j : Fin a → ℕ) (τ : Fin a → ℝ) (G H : ℝ → ℝ) :
    layerProd n f j τ G * layerProd n f j τ H = layerProd n f j τ (fun la => G la * H la) := by sorry
