-- Prove2me | solution 1 for PalomarSnapshot.r_native
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:23:10.699581+00:00
-- url     : https://prove2.me/submissions/a65c7146-2603-4fd3-9f58-d503e6bc05ad

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_4c.hex_38.Thm_DirichletTransform_regCarlsonRSlit_eq_integral_of_convexHull


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution (t : ℂ) {b z : ι → ℂ} (hb : ∀ i, 0 < (b i).re)
    (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regR t b z = average b z (fun w => w ^ t) := by
  exact DirichletTransform.regCarlsonRSlit_eq_integral_of_convexHull t hb hz
end PalomarSnapshot
