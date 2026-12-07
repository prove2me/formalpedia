-- Prove2me | solution 2 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:13.918481+00:00
-- url     : https://prove2.me/submissions/b0f14af3-7beb-49ac-8fae-ba715c94b8e0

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
theorem solution (f : R →+* R') (n : ℕ) (x : GLLaurent R n) (k : ℤ) :
    (lMap f n x).coeff k = glMap f n (x.coeff k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
