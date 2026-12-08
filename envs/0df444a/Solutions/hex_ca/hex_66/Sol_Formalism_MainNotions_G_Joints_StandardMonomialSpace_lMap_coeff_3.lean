-- Prove2me | solution 3 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:43:29.477702+00:00
-- url     : https://prove2.me/submissions/227a3586-7b81-40dd-bd68-204c0ebc63ca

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lMap; try unfold coeff; try unfold glMap; first | rfl | omega | ring | norm_num | simp_all | grind)
