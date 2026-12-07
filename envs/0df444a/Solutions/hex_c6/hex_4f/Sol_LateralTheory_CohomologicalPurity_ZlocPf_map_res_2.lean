-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.ZlocPf.map_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:34:03.535487+00:00
-- url     : https://prove2.me/submissions/e8d946b4-b56d-49b7-ad92-685984432a60

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6d.hex_06.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZlocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZlocPf
theorem solution {R : Type} [CommRing R] {G H : Shv R} (φ : G ⟶ H) {V W : Scheme.{0}} (f : V ⟶ W) (a : Sec G W) :
    Sec.map φ (Sec.res f a) = Sec.res f (Sec.map φ a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
