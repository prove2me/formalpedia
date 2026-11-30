-- Prove2me | solution 1 for AvramDividend.Classical.postPaymentReserve_stochasticIntegral_sub_dividend_stieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:10:41.622409+00:00
-- url     : https://prove2.me/submissions/06befcd9-3026-44e6-a718-32d69381844c

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_7b.hex_10.Def_StochLean_Analysis_PathVariation_StieltjesIntegral_F000
import Definitions.hex_52.hex_1d.Def_StochLean_Probability_Process_Semimartingale_StochasticIntegral_F000
import Definitions.hex_c7.hex_4a.Def_SourceProof_00a8a291a5ec377d57feab0f
import Definitions.hex_ab.hex_76.Def_SourceProof_6ed3c177b9234dc2ab8ed747
import Definitions.hex_8e.hex_cd.Def_SourceProof_63e1469ea21d6ee826860dba
import Definitions.hex_5c.hex_79.Def_SourceProof_0f1f1b63b3e52165c8596e25
import Definitions.hex_ff.hex_62.Def_SourceProof_31d0de13ef1656df97c05a7d
import Definitions.hex_db.hex_98.Def_SourceProof_707f7110645820b0d036c161
import Definitions.hex_16.hex_81.Def_SourceProof_42dda2460ed71edc7fce970c
import Theorems.hex_11.hex_b4.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_has_leftLimits
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_af.hex_01.Thm_AvramDividend_Classical_avram_gbB173_original_postpayment_dividend_locally_bounded_variation
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.EMetricSpace.BoundedVariation
open MeasureTheory ProbabilityTheory Filter Set StochLean
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D)
    (hF : F.rightCont.IsUsual P)
    (hX : IsSemimartingale X.X F.rightCont P)
    (H : ℝ≥0 → Ω → ℝ) (ha : Adapted F.rightCont H) (hr : HasCagladPaths H P) :
    ∃ (hY : IsSemimartingale (fun t ω => x + X.X t ω) F.rightCont P)
      (hU : IsSemimartingale (fun t ω => x + X.X t ω - rightLimit D t ω)
        F.rightCont P),
      ∀ᵐ ω ∂P,
        ∃ (hv : LocallyBoundedVariationOn (fun t => rightLimit D t ω) univ)
          (hc : IsCadlagPath (fun t => rightLimit D t ω)),
          ∀ t, hU.stochasticIntegral hF ha hr t ω =
            hY.stochasticIntegral hF ha hr t ω -
              pathStieltjesIntegral (fun s => rightLimit D s ω) hv hc.1 (H · ω) t := by
  have hm : HasMonotonePaths (fun t ω => rightLimit D t ω) P :=
    ae_of_all P (fun ω => avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω)
  have hc : HasCadlagPaths (fun t ω => rightLimit D t ω) P := by
    apply ae_of_all P
    intro ω
    refine ⟨fun t => dividendStrategy_rightLimit_rightContinuous D hD ω t, ?_⟩
    intro t ht
    exact dividendStrategy_rightLimit_has_leftLimits D hD ω t
      (bot_lt_iff_ne_bot.mpr ht)
  have hd := Prove2MeSourceProof.h_00a8a291a5ec377d57feab0f
    (Prove2MeSourceProof.h_6ed3c177b9234dc2ab8ed747 hm)
    (dividendStrategy_rightLimit_adapted_rightCont D hD) hF hc
  have hx : IsSemimartingale (fun (_ : ℝ≥0) (_ : Ω) => x) F.rightCont P :=
    Prove2MeSourceProof.h_0f1f1b63b3e52165c8596e25 measurable_const
  have hy := Prove2MeSourceProof.h_31d0de13ef1656df97c05a7d hx hX
  refine ⟨hy, Prove2MeSourceProof.h_63e1469ea21d6ee826860dba hy hd, ?_⟩
  have he := Prove2MeSourceProof.h_707f7110645820b0d036c161 hy hd hF ha hr
  have hs := Prove2MeSourceProof.h_42dda2460ed71edc7fce970c hd hF ha hr
  filter_upwards [he, hs] with ω heω hsω
  have hv := avram_gbB173_original_postpayment_dividend_locally_bounded_variation D hD ω
  obtain ⟨hcr, hst⟩ := hsω hv
  refine ⟨hv, hcr, ?_⟩
  intro t
  have ht := heω t
  change _ = hy.stochasticIntegral hF ha hr t ω - hd.stochasticIntegral hF ha hr t ω at ht
  rw [hst t] at ht
  exact ht
