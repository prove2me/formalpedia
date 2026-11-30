-- Prove2me | Theorems.hex_1b.hex_cb.Thm_GlobalTheory_GLm_Cell_sig_cases
-- name    : GlobalTheory.GLm.Cell.sig_cases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:01.684875+00:00
-- url     : https://prove2.me/theorems/1bcb9333-d295-5d31-a2b6-8ae80a9578e8
-- title:
--   Cell: sig cases
-- statement:
--   The Cell construction uses the sig cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L144-L148

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Cell.sig_cases (p q r j : ℕ) : ∃ k, sigI (p + r) (p + q) p j = k ∧
    ((j < p ∧ k = j) ∨ (p ≤ j ∧ j < p + r ∧ k = j + q) ∨ (p + r ≤ j ∧ j < p + r + q ∧ k + r = j) ∨
      (p + r + q ≤ j ∧ k = j)) := by sorry
