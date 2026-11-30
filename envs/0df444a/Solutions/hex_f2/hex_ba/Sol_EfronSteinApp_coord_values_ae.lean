-- Prove2me | solution 1 for EfronSteinApp.coord_values_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:14:23.439658+00:00
-- url     : https://prove2.me/submissions/825737d8-186e-4cbb-b676-0f1908332f0a

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_d4.hex_c2.Thm_EfronSteinApp_rademacher_values_ae
import Theorems.hex_bd.hex_ba.Thm_EfronSteinApp_coord_isRademacher

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable (n : ℕ)
namespace EfronSteinApp
theorem _root_.solution (i : Fin n) :
    ∀ᵐ x ∂(rademacherProductMeasure n), x i = 1 ∨ x i = -1 :=
  rademacher_values_ae (coord_isRademacher n i)
end EfronSteinApp
