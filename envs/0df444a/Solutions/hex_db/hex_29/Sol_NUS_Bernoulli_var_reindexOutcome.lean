-- Prove2me | solution 1 for NUS.Bernoulli.var_reindexOutcome
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:39:12.597856+00:00
-- url     : https://prove2.me/submissions/93a6b537-4670-47dc-91cc-fc2a55a0f3a1

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_07.hex_f5.Thm_NUS_Bernoulli_expect_reindexOutcome

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (θ : ℝ) (F : (a → Bool) → ℝ) :
    var θ F = var θ (fun w : b → Bool => F (reindexOutcome e w)) := by
  unfold var
  rw [expect_reindexOutcome e θ]
  rw [expect_reindexOutcome e θ F]
end NUS.Bernoulli
