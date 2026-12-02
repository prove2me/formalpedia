-- Prove2me | solution 1 for GlobalTheory.basis_det_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:26:16.791529+00:00
-- url     : https://prove2.me/submissions/af6043e2-44a7-4461-8f06-d4cb1190a56e

import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing Polynomial
open scoped TensorProduct
open GlobalTheory
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι]
theorem _root_.solution (e : Basis ι R S) (u : S) (v : ι → S) :
    e.det (fun i => u * v i) = Algebra.norm R u * e.det v  := by
  first
    | exact (Basis.det_comp e (Algebra.lmul R S u) v).trans (by rw [Algebra.norm_apply])
    | (rw [Algebra.norm_apply]; exact Basis.det_comp e (Algebra.lmul R S u) v)
    | exact?

