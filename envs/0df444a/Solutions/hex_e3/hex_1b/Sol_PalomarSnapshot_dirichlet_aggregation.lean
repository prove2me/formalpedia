-- Prove2me | solution 1 for PalomarSnapshot.dirichlet_aggregation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:20:45.121054+00:00
-- url     : https://prove2.me/submissions/35d450be-14ff-4fca-9086-5bd1e5291ec4

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_9b.hex_b9.Thm_ProbabilityTheory_measurePreserving_stdSimplexAggregate_dirichletMeasure


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution {κ : Type*} [Fintype κ] {q : ι → κ} (hq : Function.Surjective q)
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    MeasurePreserving (FunOnFinite.linearMap ℝ ℝ q)
      (realDirichlet b) (realDirichlet (FunOnFinite.linearMap ℝ ℝ q b)) := by
  exact ProbabilityTheory.measurePreserving_stdSimplexAggregate_dirichletMeasure hq hb
end PalomarSnapshot
