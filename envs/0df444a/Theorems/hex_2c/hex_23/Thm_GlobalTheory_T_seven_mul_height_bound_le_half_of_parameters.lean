-- Prove2me | Theorems.hex_2c.hex_23.Thm_GlobalTheory_T_seven_mul_height_bound_le_half_of_parameters
-- name    : GlobalTheory.T.seven_mul_height_bound_le_half_of_parameters
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:36:17.703091+00:00
-- url     : https://prove2.me/theorems/2c2391d8-053b-5c56-8d07-5cf1d37f854d
-- title:
--   T: seven mul height bound le half of parameters
-- statement:
--   The T construction uses the seven mul height bound le half of parameters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SevenMulHeightBoundLeHalfOfParametersStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SevenMulHeightBoundLeHalfOfParametersStatement.lean#L5-L6

import Mathlib
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SevenMulHeightBoundLeHalfOfParameters
import Mathlib
import Definitions.hex_0b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SevenMulHeightBoundLeHalfOfParametersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seven_mul_height_bound_le_half_of_parameters : ∀ (D T ρ PP κ b f r m k H TO Nb nW t : ℝ), 1 ≤ D → 0 < b → 1 ≤ f → 2 ≤ m → m ≤ k → r = k + m - 1 → 0 ≤ t → 0 ≤ κ → κ ≤ 4 * f * r * b → PP ^ 2 * D ^ 2 * k / m ≤ T → T ≤ TO → 4 * D + 4 ≤ T → ρ ≤ 3 * r * (f * (r * r * (2 * (T + D + 1)) / H + 2 * r * r * T * (2 / Real.sqrt b))) → TO * Nb * f ^ 2 * m ^ 2 * k * D * PP ≤ H → 2500 * r * (D + 1) ≤ TO → f * r * (r + 1) ≤ nW → (2 * f * m) ^ 4 * nW ≤ PP → PP ^ 3 * TO ^ 2 ≤ Real.sqrt b → TO * nW ≤ r + t → m * (t + 1) ≤ Nb → 7 * (D ^ 2 / T + D * ρ) * (PP * κ) ≤ b / 2 := by sorry
