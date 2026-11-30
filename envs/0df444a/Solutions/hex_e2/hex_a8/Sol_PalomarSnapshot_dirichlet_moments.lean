-- Prove2me | solution 1 for PalomarSnapshot.dirichlet_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:19:43.254636+00:00
-- url     : https://prove2.me/submissions/b64a61ac-67cd-4ed9-a8d0-7bff0192a879

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_5d.hex_e8.Thm_ProbabilityTheory_integral_dirichletMeasure_monomial


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution [Nonempty ι] {b : ι → ℝ} (hb : ∀ i, 0 < b i) (m : ι → ℕ) :
    ∫ u, (∏ i, u i ^ m i) ∂(realDirichlet b) =
      (∏ i, (ascPochhammer ℝ (m i)).eval (b i)) /
        (ascPochhammer ℝ (∑ i, m i)).eval (∑ i, b i) := by
  exact ProbabilityTheory.integral_dirichletMeasure_monomial hb m
end PalomarSnapshot
