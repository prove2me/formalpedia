-- Prove2me | Theorems.hex_13.hex_ab.Thm_MindUploadingTheory_fair_memory_dynamics_converge
-- name    : MindUploadingTheory.fair_memory_dynamics_converge
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:06:27.721625+00:00
-- url     : https://prove2.me/theorems/13abcce7-7617-539c-9ccd-bee5b0c88e09
-- title:
--   Every fair asynchronous run eventually reaches a common update fixed point
-- statement:
--   Finite symmetric zero-diagonal networks converge under every schedule that revisits each neuron after every time. The eventual state is fixed under every single-neuron update. No uniform bound on elapsed steps or recovery of a nominated pattern is asserted.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_1d.hex_cd.Def_MUT_AssociativeMemory
open scoped BigOperators

namespace MindUploadingTheory

theorem fair_memory_dynamics_converge (n : ℕ)
    (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (schedule : ℕ → Fin n)
    (hfair : ∀ i t, ∃ s, t ≤ s ∧ schedule s = i)
    (x0 : Fin n → Bool) :
    ∃ N : ℕ,
      (∀ t, N ≤ t → memoryRun W theta schedule x0 t = memoryRun W theta schedule x0 N) ∧
      (∀ i, memoryUpdate W theta i (memoryRun W theta schedule x0 N) =
        memoryRun W theta schedule x0 N) := by sorry

end MindUploadingTheory
