-- Prove2me | solution 1 for RMT.probability_real_le_of_ae_subset_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:01.707372+00:00
-- url     : https://prove2.me/submissions/cccb77f9-7492-406f-9cd8-de58573c2f50

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s u v : Set Ω} {a b : ℝ}
    (hs : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ u ∪ v)
    (hu : (μ u).toReal ≤ a) (hv : (μ v).toReal ≤ b) :
    (μ s).toReal ≤ a + b := by
  have hmeasure : μ s ≤ μ u + μ v :=
    (measure_mono_ae hs).trans (measure_union_le u v)
  have hfinite : μ u + μ v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ u, measure_ne_top μ v⟩
  have hreal := ENNReal.toReal_mono hfinite hmeasure
  rw [ENNReal.toReal_add (measure_ne_top μ u) (measure_ne_top μ v)] at hreal
  linarith
end RMT
