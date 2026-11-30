-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.LeafBdAdd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:45:30.281612+00:00
-- url     : https://prove2.me/submissions/da8ced08-48d8-4294-b5e6-fab8ec9c2bc1

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_fa.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdAddPf
import Theorems.hex_2a.hex_d2.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_section_boundary_of_mem_addSubgroup_closure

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
theorem _root_.solution : LeafBdAdd := by
  intro R _ K X U n W a ha
  exact etale_section_boundary_of_mem_addSubgroup_closure K _ n a ha
end LateralTheory.CohomologicalPurity.Cl.Flq
