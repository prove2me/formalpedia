-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrA.stage_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:47.635994+00:00
-- url     : https://prove2.me/submissions/bb0184ba-fabb-4642-b6c6-840da84f3377

import Mathlib
import Definitions.hex_3f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_StageStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrA
variable {K : Type*} [Field K] {d : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.CrA
theorem _root_.solution (G : ℤ → Submodule K (Fin d → K)) (hi : ℤ) : PiLocalization₂ G hi hi := by
  unfold PiLocalization₂
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent K (G hi : Set (Fin d → K))
  refine ⟨b, fun _ => hi, hli, fun x hx => ⟨hbt hx, le_rfl, le_rfl⟩, hbt, ?_⟩
  intro u' h1 h2 v hv
  have hsub : b ⊆ {x | x ∈ b ∧ u' ≤ (fun _ => hi) x} := fun x hx => ⟨hx, h2⟩
  refine Submodule.span_mono hsub ?_
  rw [hspan, Submodule.span_eq]
  rwa [← le_antisymm h2 h1]
end Formalism.MainNotions.UnusedSlot80.CrA
