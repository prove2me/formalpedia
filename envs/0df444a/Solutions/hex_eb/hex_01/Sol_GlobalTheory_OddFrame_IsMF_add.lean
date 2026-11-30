-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:59.536713+00:00
-- url     : https://prove2.me/submissions/363d38d2-9549-4f01-8d89-968e0c854dbf

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
namespace IsMF
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f g : ℍ → ℂ} (hf : IsMF Γ k f) (hg : IsMF Γ k g) :
    IsMF Γ k (f + g) := by
  refine ⟨fun γ hγ => ?_, hf.2.1.add hg.2.1, fun x => ?_⟩
  · rw [SlashAction.add_slash, hf.1 γ hγ, hg.1 γ hγ]
  · rw [SlashAction.add_slash]
    exact (hf.2.2 x).add (hg.2.2 x)
end IsMF
end GlobalTheory.OddFrame
