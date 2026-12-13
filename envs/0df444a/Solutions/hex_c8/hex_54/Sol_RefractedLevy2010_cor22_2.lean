-- Prove2me | solution 2 for RefractedLevy2010.cor22
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:30:59.952999+00:00
-- url     : https://prove2.me/submissions/d13b3585-b54c-442e-a2c2-257ad6755f39

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_1a.hex_9d.Thm_RefractedLevy2010_Bridges_refractedBoundedDebit
import Theorems.hex_f7.hex_9e.Thm_RefractedLevy2010_Bridges_bvDriverDerivative
import Theorems.hex_50.hex_80.Thm_RefractedLevy2010_Bridges_positiveDriftNoLevelOccupation
import Theorems.hex_fa.hex_55.Thm_RefractedLevy2010_Bridges_adaptedLevelAvoidance
import Theorems.hex_bc.hex_e9.Thm_RefractedLevy2010_Bridges_gaussianRefractionNonconcentration
import Theorems.hex_93.hex_d0.Thm_RefractedLevy2010_Bridges_pureJumpRefractionNonconcentration

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ a : ℝ, NoOccupationAtom P U a := by
  letI := X.isProbability
  obtain ⟨C,hC,hCa,hCb,hEq⟩ := Bridges.refractedBoundedDebit X hcomplete δ b x hδ.1.le U hU
  intro a
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hPath : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, x+X.X t.toNNReal ω-C t ω ≠ a := by
    by_cases hBV : X.BoundedVariation
    · filter_upwards [Bridges.bvDriverDerivative X hBV] with ω hω
      apply Bridges.positiveDriftNoLevelOccupation _ _ X.drift δ a (hδ.2 hBV)
        (fun t s ht hts => (hCb ω t s ht hts).2)
      exact hω.mono fun t ht => ht.const_add x
    · have hBad : ¬ Tendsto (fun h : ℝ => P {ω | |X.X h.toNNReal ω| ≤ δ*h})
          (𝓝[>] 0) (𝓝 1) := by
        by_cases hσ : 0 < X.σ
        · exact Bridges.gaussianRefractionNonconcentration X δ hδ hσ
        · exact Bridges.pureJumpRefractionNonconcentration X δ hδ
            (le_antisymm (le_of_not_gt hσ) X.σ_nonneg) hBV
      exact Bridges.adaptedLevelAvoidance X δ a x hBad C hC hCa hCb
  have hPath' : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, U t.toNNReal ω ≠ a := by
    filter_upwards [hEq,hPath] with ω he hω
    filter_upwards [hω,ae_restrict_mem measurableSet_Ioi] with t ht hz
    exact (he t (mem_Ioi.mp hz).le).symm ▸ ht
  have hUm : Measurable (fun p : Ω × ℝ => U p.2.toNNReal p.1) :=
    hU.2.1.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hSet : MeasurableSet {p : Ω × ℝ | U p.2.toNNReal p.1 ≠ a} :=
    (measurableSet_eq_fun hUm measurable_const).compl
  exact ((Measure.ae_ae_comm hSet).1 hPath').mono fun t ht => by simpa only [not_ne_iff] using ae_iff.mp ht
