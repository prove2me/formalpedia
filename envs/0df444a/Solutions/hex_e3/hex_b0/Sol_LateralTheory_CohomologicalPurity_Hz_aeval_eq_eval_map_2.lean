-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Hz.aeval_eq_eval_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:27.686483+00:00
-- url     : https://prove2.me/submissions/56cb1f97-f4e7-4473-acff-acf378bc49d3

import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale
import Definitions.hex_60.hex_e9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootStdPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
theorem solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : A[X]) (x : B) :
    aeval x p = (p.map (algebraMap A B)).eval x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
