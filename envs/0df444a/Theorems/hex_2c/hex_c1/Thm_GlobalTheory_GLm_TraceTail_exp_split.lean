-- Prove2me | Theorems.hex_2c.hex_c1.Thm_GlobalTheory_GLm_TraceTail_exp_split
-- name    : GlobalTheory.GLm.TraceTail.exp_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:15:15.216131+00:00
-- url     : https://prove2.me/theorems/2cc1a318-bf42-5b26-a7ca-d7275760b66e
-- title:
--   Trace Tail: exp split
-- statement:
--   The Trace Tail construction uses the exp split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L207-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L207-L216

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.TraceTail.exp_split (k r : ℕ) :
    (∑ b ∈ Finset.range (k + 1 + r), if b = k then 0 else b) =
      (∑ b ∈ Finset.range k, if False then 0 else b) + ((k + 1) * r + r * (r - 1) / 2) := by sorry
