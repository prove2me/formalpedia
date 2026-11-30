-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.one_tmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:34:36.075915+00:00
-- url     : https://prove2.me/submissions/9085dd71-fd3a-4e95-99f3-a867e1d018de

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution [Nontrivial Ks] (w : D) (h : (1 : Ks) ⊗ₜ[LL] w = 0) : w = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace LL D
  apply b.repr.injective
  ext i
  have h2 := congrArg (fun z => (Algebra.TensorProduct.basis Ks b).repr z i) h
  first
    | (simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, map_zero,
        Finsupp.zero_apply] at h2
       rw [map_zero, Finsupp.zero_apply]
       exact (algebraMap LL Ks).injective (h2.trans (map_zero _).symm))
    | (simp at h2
       simpa using h2)
    | (simp at h2 ⊢
       exact (algebraMap LL Ks).injective (by simpa using h2))
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
