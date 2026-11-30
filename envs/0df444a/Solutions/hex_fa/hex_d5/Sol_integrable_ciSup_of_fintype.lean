-- Prove2me | solution 1 for integrable_ciSup_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:07.051451+00:00
-- url     : https://prove2.me/submissions/d7df7a86-272d-4d62-8d73-7888fb5eab9f

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {μ : Measure Ω}
    (h_int : ∀ i, Integrable (Y i) μ) :
    Integrable (fun x => ⨆ i, Y i x) μ := by
  refine' Integrable.mono' _ _ _
  · exact fun x => ∑ i, |Y i x|
  · exact integrable_finsetSum _ fun i _ => (h_int i).abs
  · have h_aesm : ∀ i, AEStronglyMeasurable (fun x => Y i x) μ :=
      fun i => (h_int i).aestronglyMeasurable
    choose g hg using h_aesm
    refine' ⟨fun x => ⨆ i, g i x, ?_, ?_⟩
    · exact (Measurable.iSup fun i => (hg i).1.measurable).stronglyMeasurable
    · filter_upwards [ae_all_iff.2 fun i => (hg i).2] with x hx using by
        simp +decide [hx]
  · filter_upwards [] with x
    refine' abs_le.mpr ⟨?_, ?_⟩
    · exact le_trans
        (neg_le_neg
          (Finset.single_le_sum (fun i _ => abs_nonneg (Y i x))
            (Finset.mem_univ (Classical.arbitrary ι))))
        (le_trans
          (neg_le_of_abs_le
            (le_rfl : |Y (Classical.arbitrary ι) x| ≤ |Y (Classical.arbitrary ι) x|))
          (le_ciSup (Finite.bddAbove_range fun i => Y i x) (Classical.arbitrary ι)))
    · convert ciSup_le fun i =>
        show Y i x ≤ ∑ i, |Y i x| from
          le_trans (le_abs_self _) (Finset.single_le_sum
            (fun a _ => abs_nonneg (Y a x)) (Finset.mem_univ i)) using 1
