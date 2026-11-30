-- Prove2me | solution 1 for Formalism.L2.NG.AlgWt.Iso.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:29:12.624499+00:00
-- url     : https://prove2.me/submissions/72fd89a5-d7e7-4a9c-988a-87c4229d40e6

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm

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
namespace AlgWt.Iso
theorem _root_.solution {a b : AlgWt L n} (h : a.Iso b) : b.Iso a := by
  obtain ⟨T, e⟩ := h
  refine ⟨T.symm, fun γ x => ?_⟩
  apply T.injective
  rw [LinearEquiv.apply_symm_apply, e, LinearEquiv.apply_symm_apply]
end AlgWt.Iso
end Formalism.L2.NG
