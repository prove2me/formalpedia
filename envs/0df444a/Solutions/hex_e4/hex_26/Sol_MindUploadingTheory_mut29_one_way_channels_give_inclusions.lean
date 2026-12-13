-- Prove2me | solution 1 for MindUploadingTheory.mut29_one_way_channels_give_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T10:01:42.535654+00:00
-- url     : https://prove2.me/submissions/5b0bec9d-a1a2-40c0-8bdb-12658ed743da

import Definitions.hex_b0.hex_a5.Def_MUT_ControlViability
import Mathlib.Analysis.Calculus.Deriv.Comp

open MindUploadingTheory
open Set Filter

theorem solution {E F U V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace U] [TopologicalSpace V]
    (f : E → U → E) (g : F → V → F)
    (ψ : E → F) (ρ : U → V) (Dψ : E → E →L[ℝ] F)
    (hψ : ∀ b, HasFDerivAt ψ (Dψ b) b) (hρ : Continuous ρ)
    (hfield : ∀ b u, Dψ b (f b u) = g (ψ b) (ρ u))
    (K G : Set E) (T : ℝ) :
    ψ '' MUT_ViabilityKernel f K ⊆ MUT_ViabilityKernel g (ψ '' K) ∧
    ψ '' MUT_ReachAt f G T ⊆ MUT_ReachAt g (ψ '' G) T := by
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr
    (fun x => (hψ x).continuousAt)
  have hpath {u x A} (h : MUT_ControlPathOn f u x A) :
      MUT_ControlPathOn g (ρ ∘ u) (ψ ∘ x) A := by
    refine ⟨hρ.comp_continuousOn h.1, hc.comp_continuousOn h.2.1, ?_⟩
    intro t ht
    simpa only [Function.comp_apply, hfield] using
      (hψ (x t)).comp_hasDerivWithinAt t (h.2.2 t ht)
  constructor
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with ⟨u, x, hx, h, hk⟩
    exact ⟨ρ ∘ u, ψ ∘ x, congrArg ψ hx, hpath h,
      fun t ht => ⟨x t, hk t ht, rfl⟩⟩
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with ⟨hT, u, x, hx, h, hg⟩
    exact ⟨hT, ρ ∘ u, ψ ∘ x, congrArg ψ hx, hpath h, ⟨x T, hg, rfl⟩⟩
