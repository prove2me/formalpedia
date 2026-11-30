-- Prove2me | Theorems.hex_38.hex_a8.Thm_GlobalTheory_HodgeHoriz_weighted_sub
-- name    : GlobalTheory.HodgeHoriz.weighted_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:55.426486+00:00
-- url     : https://prove2.me/theorems/38a8278a-2c5e-5b7f-9e08-206b0de390af
-- title:
--   Hodge Horiz: weighted sub
-- statement:
--   The Hodge Horiz construction uses the weighted sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L50-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean#L50-L85

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz

theorem GlobalTheory.HodgeHoriz.weighted_sub {p q : ℕ} (x l : Fin p → ℝ) (y m : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ j, 0 ≤ y j) (hs : ∑ i, x i = ∑ j, y j) (hl : ∀ i j, m j ≤ l i) :
    0 ≤ ∑ i, l i * x i - ∑ j, m j * y j ∧
      ((∀ i j, m j < l i) → (∃ j, y j ≠ 0) → 0 < ∑ i, l i * x i - ∑ j, m j * y j) := by sorry
