-- Prove2me | solution 1 for sup_over_s_eq_iSup_denseSeq_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:40.783729+00:00
-- url     : https://prove2.me/submissions/98d32379-3482-4570-bf95-d940f90ef6d3

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Theorems.hex_38.hex_31.Thm_sup_subtype_eq_iSup_denseSeq

set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
omit [MeasurableSpace Ω]
theorem _root_.solution
    {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {X : A → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun (t : ↥s) => X t.1 ω)) :
    ∀ ω, (⨆ (t : ↥s), X t.1 ω) = ⨆ n : ℕ, X (denseSeqInTB hs hsne n).1 ω := by
  intro ω
  have h := sup_subtype_eq_iSup_denseSeq hs hsne (f := fun a => X a ω) (hcont ω)
  convert h using 2
