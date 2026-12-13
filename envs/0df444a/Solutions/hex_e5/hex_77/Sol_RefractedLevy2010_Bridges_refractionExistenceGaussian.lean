-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractionExistenceGaussian
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:10:13.50436+00:00
-- url     : https://prove2.me/submissions/c5d47b01-eba3-4d3a-a178-5dd89a92d010
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_98.hex_70.Thm_RefractedLevy2010_Bridges_avramGaussianMarginal
import Theorems.hex_c3.hex_a0.Thm_RefractedLevy2010_Bridges_gaussianIncrementSmallBalls
import Theorems.hex_0f.hex_a4.Thm_RefractedLevy2010_Bridges_randomRoughDriver
import Theorems.hex_7e.hex_18.Thm_RefractedLevy2010_Bridges_avoidanceDrivenExistence
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hgaussian : 0 < X.σ)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U := by
  letI := X.isProbability
  have hUBV : ¬ X.BoundedVariation := fun h => hgaussian.ne' h.1
  obtain ⟨θ,hθ,hψ⟩ := unbounded_psi_discount_denominator_eventually_linear X hUBV 0 le_rfl 1
  have hpos : 0 < X.ψ θ := lt_of_lt_of_le zero_lt_one hθ |>.trans
    (by simpa only [one_mul,add_zero] using hψ θ le_rfl)
  obtain ⟨v,hv,hLaw⟩ := RefractedLevy2010.Bridges.avramGaussianMarginal X θ (zero_le_one.trans hθ) hpos hgaussian
  let F : ℝ → Ω → ℝ := fun t ω => x + X.X t.toNNReal ω
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hF : Measurable (Function.uncurry F) :=
    measurable_const.add (hX.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hsmall (t : ℝ) (ht : 0 < t) :=
    RefractedLevy2010.Bridges.gaussianIncrementSmallBalls X v hv hLaw δ hδ.1.le x t ht
  have hNo := RefractedLevy2010.Bridges.randomRoughDriver P F hF δ hsmall
  exact RefractedLevy2010.Bridges.avoidanceDrivenExistence X hcomplete δ b x hδ.1.le
    (hNo.mono fun _ h C hc => h C b hc)
