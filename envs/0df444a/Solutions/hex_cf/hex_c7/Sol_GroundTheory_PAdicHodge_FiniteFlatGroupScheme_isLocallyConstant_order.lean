-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.isLocallyConstant_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:10.115793+00:00
-- url     : https://prove2.me/submissions/f4d82e4b-c9e8-499d-abf9-5db3b3282765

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
namespace GroundTheory.PAdicHodge.FiniteFlatGroupScheme
theorem _root_.solution (G : FiniteFlatGroupScheme.{u, v} R) :
    IsLocallyConstant G.order :=
  haveI := Module.finitePresentation_of_projective R G.H
  Module.isLocallyConstant_rankAtStalk
end GroundTheory.PAdicHodge.FiniteFlatGroupScheme
