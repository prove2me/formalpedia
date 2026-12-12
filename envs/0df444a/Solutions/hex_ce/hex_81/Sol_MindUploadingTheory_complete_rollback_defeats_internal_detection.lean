-- Prove2me | solution 1 for MindUploadingTheory.complete_rollback_defeats_internal_detection
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:51:10.389264+00:00
-- url     : https://prove2.me/submissions/17f7d453-770c-4a6e-b9b3-6cb3eda2c87f

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators

open MindUploadingTheory

theorem solution
    {Seed S I O : Type} [Fintype Seed]
    (ρ : Seed → ℝ) (hρ : IsFiniteLaw ρ)
    (fresh restored : Seed → S) (hrestore : ∀ r, restored r = fresh r)
    (F : S → I → S × O) (client : List O → I) (n : ℕ)
    (alarm : List O → ℝ)
    (halarm : ∀ transcript, 0 ≤ alarm transcript ∧ alarm transcript ≤ 1) :
    (∑ r, ρ r * alarm (mutLocalTranscript F client n (fresh r) [])) +
    (∑ r, ρ r * (1 - alarm (mutLocalTranscript F client n (restored r) []))) = 1 := by
  have eq : restored = fresh := funext hrestore
  rw [eq, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) hρ.2
  intro r _
  rw [← mul_add, add_comm _ (1 - _), sub_add_cancel, mul_one]
