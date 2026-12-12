-- Prove2me | Theorems.hex_0d.hex_9f.Thm_MindUploadingTheory_controlled_lumping_full_trace_iff
-- name    : MindUploadingTheory.controlled_lumping_full_trace_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:52:34.565962+00:00
-- url     : https://prove2.me/theorems/0d9fcc1f-5a1b-58b8-9a50-79395bb41a63
-- title:
--   Strong lumpability characterizes exact controlled quotient closure
-- statement:
--   For finite nonempty state and input spaces, a finite retained-state space, a surjective retained-state map, and a deterministic readout factoring through that map, strong lumpability is equivalent to existence of a stochastic quotient kernel that equals every source row's block masses and preserves every finite output-word probability under every initial probability law and every common randomized observation-history policy.
-- source:
--   https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/01-foundations.md, §K05; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/02-mathematics-information-learning.md, §A01-L1; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/03-physics-biology-neuroscience.md, §B13-L2. These are the exact controlled finite-model source statements. Related background only: https://arxiv.org/html/0710.1986v2, §2, Theorem 1 and equation (1).

import Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
open scoped BigOperators

namespace MindUploadingTheory
theorem controlled_lumping_full_trace_iff
    {S A W Y : Type} [Fintype S] [Fintype A] [Fintype W]
    [Nonempty S] [Nonempty A] [DecidableEq W] [DecidableEq Y]
    (P : A → S → S → ℝ) (ω : S → W) (readout : W → Y)
    (hP : controlledKernel P) (hω : Function.Surjective ω) :
    stronglyLumpable P ω ↔
      ∃ Q : A → W → W → ℝ, controlledKernel Q ∧
        (∀ a s w, Q a (ω s) w = blockMass P ω a s w) ∧
        (∀ μ : S → ℝ, IsFiniteLaw μ →
          ∀ π : List Y → A → ℝ, (∀ history, IsFiniteLaw (π history)) →
            ∀ ys : List Y,
              observedTraceLaw P (readout ∘ ω) μ π ys =
              observedTraceLaw Q readout (lumpedInitial ω μ) π ys) := by sorry
end MindUploadingTheory
