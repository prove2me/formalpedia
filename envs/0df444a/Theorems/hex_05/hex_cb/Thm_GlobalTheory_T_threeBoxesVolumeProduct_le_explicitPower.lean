-- Prove2me | Theorems.hex_05.hex_cb.Thm_GlobalTheory_T_threeBoxesVolumeProduct_le_explicitPower
-- name    : GlobalTheory.T.threeBoxesVolumeProduct_le_explicitPower
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:52:09.645954+00:00
-- url     : https://prove2.me/theorems/05cb05bd-3401-5b0c-8fa3-1f742997d531
-- title:
--   T: three Boxes Volume Product le explicit Power
-- statement:
--   The T construction uses the three Boxes Volume Product le explicit Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThreeBoxesVolumeProductLeExplicitPowerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThreeBoxesVolumeProductLeExplicitPowerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThreeBoxesVolumeProductLeExplicitPower
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_4c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThreeBoxesVolumeProductLeExplicitPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.threeBoxesVolumeProduct_le_explicitPower : ∀ (r : ℕ) (R₀ De : ℝ), 1 ≤ r → 1 ≤ R₀ → 1 ≤ De → (Real.pi * (R₀ ^ (2 * r) * De) ^ 2) ^ (r * (r - 1) / 2) * ((Real.pi * (r * R₀ ^ (4 * r - 2) * De ^ 2) ^ 2) ^ (r * (r - 1) / 2) * (2 * (r * R₀ ^ (4 * r - 2) * De ^ 2)) ^ r) * ((Real.pi * (r * R₀ ^ (2 * r - 1) * De) ^ 2) ^ (3 * r) * 4 * (r * R₀ ^ (2 * r - 1) * De) ^ (2 * r ^ 2 + 2 * r) * Real.pi ^ (r ^ 2)) ≤ (4 * r : ℝ) ^ (11 * r ^ 2) * R₀ ^ (20 * r ^ 3) * De ^ (12 * r ^ 2) := by sorry
