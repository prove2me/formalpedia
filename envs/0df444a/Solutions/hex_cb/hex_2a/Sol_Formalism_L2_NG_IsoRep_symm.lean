-- Prove2me | solution 1 for Formalism.L2.NG.IsoRep.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:25:48.248099+00:00
-- url     : https://prove2.me/submissions/fb8f4554-2245-4d91-be2e-cdf17260688d

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
open Formalism.L2.NG
open NumberField ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']
namespace Formalism.L2.NG
namespace IsoRep
theorem _root_.solution {S : Submodule ℂ (GAf L n → W)} {S' : Submodule ℂ (GAf L n → W')}
    (hS : ∀ h, ∀ f ∈ S, rt L n h f ∈ S) (h1 : IsoRep S S') : IsoRep S' S := by
  obtain ⟨T, e⟩ := h1
  refine ⟨T.symm, fun h g g' hg => ?_⟩
  have key := e h (T.symm g) ⟨rt L n h (T.symm g : GAf L n → W), hS h _ (T.symm g).2⟩ rfl
  rw [LinearEquiv.apply_symm_apply, ← hg] at key
  have : T ⟨rt L n h (T.symm g : GAf L n → W), hS h _ (T.symm g).2⟩ = g' := Subtype.ext key
  rw [← this, LinearEquiv.symm_apply_apply]
end IsoRep
end Formalism.L2.NG
