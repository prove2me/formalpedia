-- Prove2me | Theorems.hex_3f.hex_a0.Thm_GlobalTheory_GLm_OpenCell_good_iff
-- name    : GlobalTheory.GLm.OpenCell.good_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:47:38.712271+00:00
-- url     : https://prove2.me/theorems/3fa075b6-fa70-55d0-ac65-beb888fcb3f0
-- title:
--   Open Cell: good iff
-- statement:
--   The Open Cell construction uses the good iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L81-L91

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a)
include hσ

theorem GlobalTheory.GLm.OpenCell.good_iff (x : Gn g (a + b)) :
    (IsUniUp (x : Mt g (a + b)) ∧ InPar a (((pm g σ)⁻¹ * x * pm g σ : Gn g (a + b)) : Mt g (a + b))) ↔
      Good b (x : Mt g (a + b)) := by sorry
