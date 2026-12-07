-- Prove2me | solution 2 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:51.360536+00:00
-- url     : https://prove2.me/submissions/59aa5680-ca96-4574-a13c-6204a9ca991e

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
theorem solution (G : FiniteFlatGroupScheme.{u, v} R) (p : PrimeSpectrum R) :
    G.order p = Module.rankAtStalk G.H p := by 
  rfl
