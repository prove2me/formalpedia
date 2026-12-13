-- Prove2me | Theorems.hex_2e.hex_65.Thm_MindUploadingTheory_exponential_memory_realization
-- name    : MindUploadingTheory.exponential_memory_realization
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:02:22.267884+00:00
-- url     : https://prove2.me/theorems/2e654c6f-866e-5226-a76f-da093885c583
-- title:
--   Exact realization and uniqueness of finite auxiliary memory states
-- statement:
--   A finite decaying exponential kernel is exactly the weighted output of its initially empty first-order auxiliary states, and every solution of those auxiliary ODEs with zero initial conditions agrees on nonnegative time. This does not assert that arbitrary biological kernels are finite exponential sums.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Assumptions and restricted model are reproduced in the proposal.

import Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
open scoped BigOperators

namespace MindUploadingTheory

theorem exponential_memory_realization (m : ℕ) (a b beta : Fin m → ℝ)
    (hbeta : ∀ j, 0 < beta j) (u : ℝ → ℝ) (hu : Continuous u) :
    (∀ t : ℝ, 0 ≤ t →
      memoryConvolution (expMemoryKernel a b beta) u t =
        ∑ j, a j * expMemoryState (beta j) (b j) u t) ∧
    (∀ q : Fin m → ℝ → ℝ,
      (∀ j, q j 0 = 0) →
      (∀ j t, 0 ≤ t → HasDerivAt (q j) (-beta j * q j t + b j * u t) t) →
      ∀ j t, 0 ≤ t → q j t = expMemoryState (beta j) (b j) u t) := by sorry

end MindUploadingTheory
