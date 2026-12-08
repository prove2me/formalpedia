-- Prove2me | Theorems.hex_10.hex_da.Thm_GlobalTheory_ResLine_exists_shell_of_le_one
-- name    : GlobalTheory.ResLine.exists_shell_of_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T04:26:13.468488+00:00
-- url     : https://prove2.me/theorems/10daea4e-9c80-58fe-9315-43362f1a3b95
-- title:
--   Res Line: exists shell of le one
-- statement:
--   The Res Line construction uses the exists shell of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLintegralRpowLeOfShellBound.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulLintegralRpowLeOfShellBound.lean#L8-L19

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine

theorem GlobalTheory.ResLine.exists_shell_of_le_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ∃ j : ℕ, Real.exp (-(j + 1 : ℝ)) < t ∧ t ≤ Real.exp (-(j : ℝ)) := by sorry
