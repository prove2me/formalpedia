-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.etale_sheaf_sections_restriction_of_zero_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:08.446024+00:00
-- url     : https://prove2.me/submissions/75761099-88ee-4b45-ac5c-6d1ac19fbcad

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_6b.hex_8d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTopPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq
namespace LateralTheory.CohomologicalPurity.Cl.Flq
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    Sec.res f (0 : Sec F Z) = 0 := by
  show (F.obj.map f.op).hom 0 = 0
  exact map_zero _
end LateralTheory.CohomologicalPurity.Cl.Flq
