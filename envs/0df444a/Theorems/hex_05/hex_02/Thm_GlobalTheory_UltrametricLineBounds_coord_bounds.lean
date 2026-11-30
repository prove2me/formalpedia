-- Prove2me | Theorems.hex_05.hex_02.Thm_GlobalTheory_UltrametricLineBounds_coord_bounds
-- name    : GlobalTheory.UltrametricLineBounds.coord_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:55:06.50502+00:00
-- url     : https://prove2.me/theorems/0502dc75-0442-4437-a7e3-50d4803e367e
-- title:
--   Ultrametric Line Bounds: coord bounds
-- statement:
--   The Ultrametric Line Bounds construction uses the coord bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L46-L65

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.UltrametricLineBounds.coord_bounds {A B x y : K} {M : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hM : 1 < M)
    (hx : M ≤ ‖x‖) (h : y ^ 2 = x ^ 3 + A * x + B) :
    y ≠ 0 ∧ ‖x / y‖ ≤ √(M⁻¹) ∧ ‖1 / y‖ ≤ √(M⁻¹) := by sorry
