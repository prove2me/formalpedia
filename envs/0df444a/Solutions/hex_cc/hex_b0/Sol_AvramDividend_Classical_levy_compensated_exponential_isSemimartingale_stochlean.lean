-- Prove2me | solution 1 for AvramDividend.Classical.levy_compensated_exponential_isSemimartingale_stochlean
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:51.059972+00:00
-- url     : https://prove2.me/submissions/676e0c13-ddf4-4662-868c-16c7007d5bbe

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
import Theorems.hex_b7.hex_07.Thm_AvramDividend_Classical_levy_compensated_exponential_martingale
import Definitions.hex_ad.hex_4f.Def_SourceProof_5be316bda063706d2135fb14
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    [SigmaFiniteFiltration P 𝓕]
    (X : SpectrallyNegativeLevy P 𝓕)
    (hF : 𝓕.IsUsual P) (θ : ℝ) (hθ : 0 ≤ θ) :
    IsSemimartingale (fun t ω =>
      Real.exp (θ * X.X t ω - (t : ℝ) * X.ψ θ)) 𝓕 P := by
  have hmart := levy_compensated_exponential_martingale X θ hθ
  apply Prove2MeSourceProof.h_5be316bda063706d2135fb14 hmart hF
  · apply Filter.Eventually.of_forall
    intro ω
    constructor
    · intro t
      exact Real.continuous_exp.continuousAt.tendsto.comp (((X.rightCont ω t).const_mul θ).sub (NNReal.continuous_coe.continuousWithinAt.mul_const (X.ψ θ))).tendsto
    · intro t ht
      obtain ⟨l, hl⟩ := X.leftLim ω t (bot_lt_iff_ne_bot.mpr ht)
      refine ⟨Real.exp (θ * l - (t : ℝ) * X.ψ θ), ?_⟩
      have hc : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (nhdsWithin t (Iio t)) (nhds (t : ℝ)) := NNReal.continuous_coe.continuousWithinAt
      exact Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul hl).sub (hc.mul tendsto_const_nhds))
  · intro T
    apply (memLp_two_iff_integrable_sq (hmart.integrable T).aestronglyMeasurable).2
    have hI := (X.laplace T (2 * θ) (by positivity)).1.const_mul (Real.exp (-(2 * (T : ℝ) * X.ψ θ)))
    apply hI.congr
    apply Filter.Eventually.of_forall
    intro ω
    change Real.exp _ * Real.exp _ = (Real.exp _) ^ 2
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
