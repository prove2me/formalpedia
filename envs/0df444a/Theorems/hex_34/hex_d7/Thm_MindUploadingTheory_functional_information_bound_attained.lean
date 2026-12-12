-- Prove2me | Theorems.hex_34.hex_d7.Thm_MindUploadingTheory_functional_information_bound_attained
-- name    : MindUploadingTheory.functional_information_bound_attained
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:00:53.689112+00:00
-- url     : https://prove2.me/theorems/34d76d02-a94d-5aab-9719-a1f58bf8ede0
-- title:
--   Task-class coding attains the exact information bound
-- statement:
--   Encoding the task class itself gives a valid stochastic channel and attains the class-entropy bound exactly. Together with the lower-bound milestone this specifies the minimum information over all finite alphabets and exact decoders.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), selected and explicitly specified extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact finite-model scope is stated in this proposal; no full-paper formalization is claimed.

import Definitions.hex_a9.hex_91.Def_MUT_FunctionalInformation
open scoped BigOperators

namespace MindUploadingTheory

theorem functional_information_bound_attained
    {X C : Type} [Fintype X] [Fintype C] [DecidableEq C]
    (p : X → ℝ) (task : X → C) (hp : IsFiniteLaw p) :
    (∀ x, IsFiniteLaw (fun c => if task x = c then (1:ℝ) else 0)) ∧
    finiteMutualInformation p (fun x c => if task x = c then 1 else 0) =
      finiteEntropy (fun c => ∑ x, if task x = c then p x else 0) := by sorry

end MindUploadingTheory
