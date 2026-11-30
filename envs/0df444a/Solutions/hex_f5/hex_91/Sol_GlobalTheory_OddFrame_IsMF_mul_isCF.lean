-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.mul_isCF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:48.899634+00:00
-- url     : https://prove2.me/submissions/72d5d738-ea5e-432f-9fbb-9facc060ae9f

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_22.hex_c2.Thm_GlobalTheory_OddFrame_IsMF_mul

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k l m : ℤ} {f g : ℍ → ℂ} (hf : IsMF Γ k f) (hg : IsCF Γ l g)
    (hm : m = k + l) : IsCF Γ m (f * g) := by
  subst hm
  refine ⟨fun γ hγ => ?_, hf.2.1.mul hg.2.1, fun x => ?_⟩
  · rw [ModularForm.mul_slash_SL2, hf.1 γ hγ, hg.1 γ hγ]
  · rw [ModularForm.mul_slash_SL2]
    exact (hf.2.2 x).mul_zeroAtFilter (hg.2.2 x)
end IsMF
end GlobalTheory.OddFrame
