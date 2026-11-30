-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.SuppIn.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:52:42.159788+00:00
-- url     : https://prove2.me/submissions/67fa4636-2c71-4662-a622-28d12697af04

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace SuppIn
theorem _root_.solution {n : ℕ} {s : Set ℤ} {x y : GLLaurent R n} (hx : SuppIn s x) (hy : SuppIn s y) :
    SuppIn s (x + y) := by
  intro m h
  by_contra hm
  have h1 : x.coeff m = 0 := by by_contra h1; exact hm (hx m h1)
  have h2 : y.coeff m = 0 := by by_contra h2; exact hm (hy m h2)
  apply h
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
end SuppIn
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
