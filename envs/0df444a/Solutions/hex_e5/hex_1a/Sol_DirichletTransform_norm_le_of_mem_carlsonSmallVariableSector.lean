-- Prove2me | solution 1 for DirichletTransform.norm_le_of_mem_carlsonSmallVariableSector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:05.393755+00:00
-- url     : https://prove2.me/submissions/35b44f99-ea30-4616-8c0e-bef17c8099fa

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable

set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {δ r : ℝ} {w : ℂ}
    (hw : w ∈ carlsonSmallVariableSector δ r) : ‖w‖ ≤ r :=
  hw.1
end DirichletTransform
