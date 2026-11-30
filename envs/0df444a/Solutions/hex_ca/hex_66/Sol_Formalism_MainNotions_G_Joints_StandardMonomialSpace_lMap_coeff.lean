-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:56.982587+00:00
-- url     : https://prove2.me/submissions/c982f554-b9c9-4da1-b9aa-582ad377e62e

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
variable {R R' : Type} [CommRing R] [CommRing R']
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (f : R →+* R') (n : ℕ) (x : GLLaurent R n) (k : ℤ) :
    (lMap f n x).coeff k = glMap f n (x.coeff k) := AddMonoidAlgebra.coeff_mapRingHom _ _ _
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
