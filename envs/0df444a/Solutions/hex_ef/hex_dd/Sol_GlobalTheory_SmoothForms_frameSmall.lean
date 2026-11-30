-- Prove2me | solution 1 for GlobalTheory.SmoothForms.frameSmall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T21:18:23.617406+00:00
-- url     : https://prove2.me/submissions/dc34e532-c7cc-4e62-8115-f449e41b49fd

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLieDataCircle
import Definitions.hex_57.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalAnisotropicFrameBoundedCM
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_SmoothForms_exists_small_frame_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmoothForms NumberField Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SmoothForms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.SmoothForms
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], FrameSmall E := by
  intro E _ _ _ n
  obtain ⟨k, hk⟩ := exists_small_frame_mem (E := E) n
  refine ⟨k, fun V _ _ _ h Λ N ν B hn H => ?_⟩
  obtain ⟨v, h1, h2, h3⟩ := hk V h Λ N ν B H B H.two_le ⊤ (by rw [finrank_top, hn])
    (fun y _ hy => H.nondeg y fun x => hy x trivial) (by simp [H.span])
  exact ⟨v, fun i => (h1 i).1, h2, h3⟩
end GlobalTheory.SmoothForms
