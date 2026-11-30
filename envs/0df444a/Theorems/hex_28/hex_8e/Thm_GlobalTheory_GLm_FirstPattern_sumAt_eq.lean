-- Prove2me | Theorems.hex_28.hex_8e.Thm_GlobalTheory_GLm_FirstPattern_sumAt_eq
-- name    : GlobalTheory.GLm.FirstPattern.sumAt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:43:49.367336+00:00
-- url     : https://prove2.me/theorems/288e7c9a-9f54-51cf-92dd-dbe2606c12ff
-- title:
--   First Pattern: sum At eq
-- statement:
--   The First Pattern construction uses the sum At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrFirstPattern.lean#L78-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrFirstPattern.lean#L78-L106

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_c2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjRenumber
import Definitions.hex_74.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrFirstPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.FirstPattern

theorem GlobalTheory.GLm.FirstPattern.sumAt_eq {g : ℕ} [Fact g.Prime] (N k : ℕ) (M : Mt g N) (hz : ∀ a, a < k → entN M a k = 0) :
    sumAt (fun a b : Fin N => (b : ℕ) = a + 1 ∧ (b : ℕ) ≠ k) M =
      ∑ i ∈ Finset.range (N - 1), entN M i (i + 1) := by sorry
