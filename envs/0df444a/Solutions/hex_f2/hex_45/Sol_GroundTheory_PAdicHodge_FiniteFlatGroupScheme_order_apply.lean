-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:19.563582+00:00
-- url     : https://prove2.me/submissions/ea316356-3126-4118-b116-e8d4bee41194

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
theorem _root_.solution (G : FiniteFlatGroupScheme.{u, v} R) (p : PrimeSpectrum R) :
    G.order p = Module.rankAtStalk G.H p := rfl
end GroundTheory.PAdicHodge.FiniteFlatGroupScheme
