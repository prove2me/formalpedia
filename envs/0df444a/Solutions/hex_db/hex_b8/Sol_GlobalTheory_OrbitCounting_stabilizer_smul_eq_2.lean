-- Prove2me | solution 2 for GlobalTheory.OrbitCounting.stabilizer_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:32.317577+00:00
-- url     : https://prove2.me/submissions/66fa0afe-1a59-441c-899f-e656ff5ff61f

import Mathlib
import Definitions.hex_4a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumOrbitsCountingPrincipleFiniteFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.OrbitCounting
theorem solution {G X : Type} [CommGroup G] [MulAction G X] (g : G) (x : X) :
    MulAction.stabilizer G (g • x) = MulAction.stabilizer G x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
