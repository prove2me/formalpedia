-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.eval_map_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:35.072063+00:00
-- url     : https://prove2.me/submissions/b42f9956-174e-4832-a298-0a5adaf3278f

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]
namespace LateralTheory.E.AICExtPf
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] (P : A[X]) (g : A →+* B) (a : A) :
    (P.map g).eval (g a) = g (P.eval a) := by
  rw [eval_map, eval₂_at_apply]
end LateralTheory.E.AICExtPf
