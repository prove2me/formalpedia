-- Prove2me | solution 2 for GroundTheory.Automorphic.Spherical.mem_symmetricLaurent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:47.272556+00:00
-- url     : https://prove2.me/submissions/720d3eb6-7b71-499f-a0a9-4b1b652c5441

import Mathlib
import Definitions.hex_a2.hex_c8.Def_GroundTheory_AutomorphicForms_SphericalLaurent
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open AddMonoidAlgebra MvPolynomial
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
theorem solution {p : LaurentRing n} :
    p ∈ symmetricLaurent n ↔ ∀ σ, permAct σ p = p := by 
  exact Iff.rfl
