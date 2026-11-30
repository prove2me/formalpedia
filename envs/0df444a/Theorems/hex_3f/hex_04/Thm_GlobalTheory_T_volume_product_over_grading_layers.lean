-- Prove2me | Theorems.hex_3f.hex_04.Thm_GlobalTheory_T_volume_product_over_grading_layers
-- name    : GlobalTheory.T.volume_product_over_grading_layers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:52:40.893445+00:00
-- url     : https://prove2.me/theorems/3f049eed-db1b-54a3-ba84-745b77e8dd56
-- title:
--   T: volume product over grading layers
-- statement:
--   The T construction uses the volume product over grading layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeProductOverGradingLayersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeProductOverGradingLayersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayers
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_bb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volume_product_over_grading_layers : ∀ (ι : Type) [Fintype ι] (d m : ℕ) (deg : Fin d → ℕ) (D : ∀ c : ℕ, Set (ι → {i : Fin d // deg i = c} → ℝ)), (ι → ∀ i, deg i < m) → (∀ c, MeasurableSet (D c)) → volume {x : ι → Fin d → ℝ | ∀ c < m, (fun v (i : {i : Fin d // deg i = c}) => x v i.1) ∈ D c} = ∏ c ∈ Finset.range m, volume (D c) := by sorry
