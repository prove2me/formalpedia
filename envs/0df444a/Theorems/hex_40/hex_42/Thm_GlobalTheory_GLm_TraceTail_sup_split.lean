-- Prove2me | Theorems.hex_40.hex_42.Thm_GlobalTheory_GLm_TraceTail_sup_split
-- name    : GlobalTheory.GLm.TraceTail.sup_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:17:25.781919+00:00
-- url     : https://prove2.me/theorems/4042e6f9-227f-5ed7-af79-c830b61fa173
-- title:
--   Trace Tail: sup split
-- statement:
--   The Trace Tail construction uses the sup split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L194-L205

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

theorem GlobalTheory.GLm.TraceTail.sup_split {N k : ℕ} (hk : k < N) (x : Mt g N) (h0 : ∀ a, a < k → entN x a k = 0) :
    ∑ i ∈ Finset.range (N - 1), entN x i (i + 1) =
      ∑ i ∈ Finset.range (k - 1), entN (tl k x) i (i + 1) + supFrom k x := by sorry
