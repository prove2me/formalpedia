-- Prove2me | Theorems.hex_3c.hex_26.Thm_MindUploadingTheory_controlled_lumping_quotient_exists
-- name    : MindUploadingTheory.controlled_lumping_quotient_exists
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:52:16.176801+00:00
-- url     : https://prove2.me/theorems/3c268f7a-afc7-55df-a07f-b8d771cc6a6a
-- title:
--   A stochastic quotient kernel exists under strong lumpability
-- statement:
--   For any finite nonempty hidden-state space, finite retained-state space, input-indexed stochastic kernel, and surjective retained-state map, strong lumpability implies existence of a nonnegative row-normalized quotient kernel whose rows equal the original probabilities aggregated over retained-state fibers.
-- source:
--   https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/01-foundations.md, §K05; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/02-mathematics-information-learning.md, §A01-L1; https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/blob/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book/chapters/03-physics-biology-neuroscience.md, §B13-L2. These are the exact controlled finite-model source statements. Related background only: https://arxiv.org/html/0710.1986v2, §2, Theorem 1 and equation (1).

import Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
open scoped BigOperators

namespace MindUploadingTheory
theorem controlled_lumping_quotient_exists
    {S A W : Type} [Fintype S] [Fintype W] [Nonempty S] [DecidableEq W]
    (P : A → S → S → ℝ) (ω : S → W)
    (hP : controlledKernel P) (hω : Function.Surjective ω)
    (hL : stronglyLumpable P ω) :
    ∃ Q : A → W → W → ℝ, controlledKernel Q ∧
      ∀ a s w, Q a (ω s) w = blockMass P ω a s w := by sorry
end MindUploadingTheory
