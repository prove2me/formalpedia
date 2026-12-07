-- Prove2me | solution 2 for LateralTheory.E.AICExtPf.eval_map_hom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:21.955316+00:00
-- url     : https://prove2.me/submissions/eef2063d-3251-442d-b145-3d49a231ca20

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
theorem solution {A B : Type*} [CommRing A] [CommRing B] (P : A[X]) (g : A →+* B) (a : A) :
    (P.map g).eval (g a) = g (P.eval a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
