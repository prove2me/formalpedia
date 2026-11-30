-- Prove2me | solution 1 for P2M_NRR_ConvexSubbody_eq_of_subset_of_area_eq__f4e36e5ffcf2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:39:07.834967+00:00
-- url     : https://prove2.me/submissions/069aca91-86f8-4994-87fd-5601cd21752b

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Theorems.hex_06.hex_b1.Thm_NRR_ConvexSubbody_eq_of_subset_of_area_eq

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {C D : ConvexSubbody K}
    (hCD : (C : Set Plane) ⊆ D)
    (harea : C.area = D.area)
    (hDpos : 0 < D.area) :
    C = D :=
  eq_of_subset_of_area_eq hCD harea hDpos
end NRR.ConvexSubbody
