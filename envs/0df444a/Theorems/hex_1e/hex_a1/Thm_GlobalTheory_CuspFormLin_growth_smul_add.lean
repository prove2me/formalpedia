-- Prove2me | Theorems.hex_1e.hex_a1.Thm_GlobalTheory_CuspFormLin_growth_smul_add
-- name    : GlobalTheory.CuspFormLin.growth_smul_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:08:57.966121+00:00
-- url     : https://prove2.me/theorems/1ea1cdb8-7e6e-5407-ac94-445a036db0e7
-- title:
--   Cusp Form Lin: growth smul add
-- statement:
--   The Cusp Form Lin construction uses the growth smul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLinearCombination.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLinearCombination.lean#L10-L26

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspFormLin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {d : ℕ}

theorem GlobalTheory.CuspFormLin.growth_smul_add (c : ℂ) {f f' : GL (Fin d) (Cinf E) → ℂ}
    (h : ∃ (C : ℝ) (N : ℕ), ∀ y, ‖f y‖ ≤ C * height y ^ N)
    (h' : ∃ (C : ℝ) (N : ℕ), ∀ y, ‖f' y‖ ≤ C * height y ^ N) :
    ∃ (C : ℝ) (N : ℕ), ∀ y, ‖c * f y + f' y‖ ≤ C * height y ^ N := by sorry
