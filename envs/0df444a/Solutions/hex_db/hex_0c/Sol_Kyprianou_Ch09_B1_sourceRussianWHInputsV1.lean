-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianWHInputsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:44:00.930477+00:00
-- url     : https://prove2.me/submissions/47ed6c78-f538-4000-941e-8f986fe58d80

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_81.hex_b3.Thm_Kyprianou_Ch08_StageB_p2m88_source_avram_infimum_cdf
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_43.hex_90.Thm_AvramDividend_Classical_levy_exponential_real_clock_extrema_drawdown_measurable
import Theorems.hex_39.hex_37.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_P_exp_clock_sup_drawdown_indepFun
import Theorems.hex_8e.hex_cb.Thm_AvramDividend_Classical_levy_positive_root_true_exp_clock_supremum_full_law_ws01d
import Theorems.hex_06.hex_e3.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_drawdown_infimum_marginal_law
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1

/-- All distributional inputs of the original-measure Russian resolvent
for the actual source path and the exponential observation clock. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hVq : V q = W) (hq : 0 < q)
    (hφ : 0 < Phi ψ q)
    (hB : ∀ᵐ w ∂P, ∀ t : ℝ≥0, BddAbove ((fun s => D.X s w) '' Icc 0 t)) :
    let M := P.prod (expMeasure q)
    let S := fun u : Ω × ℝ => pathSupAt D.X (↑(u.2.toNNReal) : WithTop ℝ≥0) u.1
    let J := fun u : Ω × ℝ => S u - D.X (u.2.toNNReal) u.1
    AEMeasurable S M ∧ AEMeasurable J M ∧ IndepFun S J M ∧
      M.map S = expMeasure (Phi ψ q) ∧ (M.map J) (Iio 0) = 0 ∧
      ∀ y ≥ 0, cdf (M.map J) y = q / Phi ψ q * W y - q * ∫ s in (0 : ℝ)..y, W s := by
  intro M S J
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  obtain ⟨F, A, hAX, _, _, _, hAψ⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  let SA : Ω × ℝ → ℝ := fun u => AvramDividend.Classical.runningSup A u.2.toNNReal u.1
  let JA : Ω × ℝ → ℝ := fun u => SA u - A.X u.2.toNNReal u.1
  let IA : Ω × ℝ → ℝ := fun u => -sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ u.2.toNNReal ∧ y = A.X s u.1}
  have hraw (w : Ω) (t : ℝ≥0) :
      AvramDividend.Classical.runningSup A t w = pathSupAt A.X (↑t : WithTop ℝ≥0) w := by
    rw [(AvramDividend.Classical.runningSup_eq_rawSup_nonneg A t w).1, ← sSup_range]
    unfold pathSupAt
    congr 1
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,WithTop.coe_le_coe.mpr u.2.2,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,⟨bot_le,WithTop.coe_le_coe.mp hu⟩⟩,rfl⟩
  have hQ : Measure.QuasiMeasurePreserving (Prod.fst : Ω × ℝ → Ω) M P :=
    Measure.quasiMeasurePreserving_fst
  have hAX' : ∀ᵐ u : Ω × ℝ ∂M, ∀ t, A.X t u.1 = D.X t u.1 :=
    hQ.tendsto_ae hAX
  have hSAeq : SA =ᵐ[M] S := by
    filter_upwards [hAX'] with u hu
    change AvramDividend.Classical.runningSup A u.2.toNNReal u.1 = _
    rw [hraw]
    simp only [S, pathSupAt, hu]
  have hJAeq : JA =ᵐ[M] J := by
    filter_upwards [hAX',hSAeq] with u hu he
    exact congrArg₂ (· - ·) he (hu _)
  have hm := AvramDividend.Classical.levy_exponential_real_clock_extrema_drawdown_measurable A
  have hSAm : Measurable SA := hm.fst.fst
  have hJAm : Measurable JA := hm.snd
  have hSm : AEMeasurable S M := hSAm.aemeasurable.congr hSAeq
  have hJm : AEMeasurable J M := hJAm.aemeasurable.congr hJAeq
  have hInd : IndepFun S J M :=
    (AvramDividend.Classical.avram_ws01e_bt_new_original_P_exp_clock_sup_drawdown_indepFun A q hq).congr hSAeq hJAeq
  have hqA : A.ψ (Phi ψ q) = q := (hAψ _ hφ.le).trans ((hV q hq.le).1.2.1.2)
  have hSLaw : M.map S = expMeasure (Phi ψ q) :=
    (Measure.map_congr hSAeq).symm.trans
      (AvramDividend.Classical.levy_positive_root_true_exp_clock_supremum_full_law_ws01d A q hq _ hφ hqA)
  have hJNonneg : ∀ᵐ u : Ω × ℝ ∂M, 0 ≤ J u := by
    filter_upwards [hQ.tendsto_ae hB] with u hu
    let t := u.2.toNNReal
    have ht : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
      ext s
      exact ⟨fun h => ⟨bot_le,WithTop.coe_le_coe.mp h⟩,
        fun h => WithTop.coe_le_coe.mpr h.2⟩
    change 0 ≤ pathSupAt D.X (↑t : WithTop ℝ≥0) u.1 - D.X t u.1
    rw [pathSupAt, ht]
    exact sub_nonneg.mpr (le_csSup (hu t) ⟨t,⟨bot_le,le_rfl⟩,rfl⟩)
  have hν0 : (M.map J) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hJm measurableSet_Iio]
    simpa only [Set.preimage, Set.mem_Iio, not_le] using (ae_iff.mp hJNonneg)
  have hJLaw : M.map J = M.map IA := by
    rw [← Measure.map_congr hJAeq]
    simpa [M, JA, SA, IA, A.X_zero] using
      AvramDividend.Classical.avram_ws01e_bt_new_original_clock_drawdown_infimum_marginal_law A q hq
  refine ⟨hSm,hJm,hInd,hSLaw,hν0,?_⟩
  intro y hy
  rw [hJLaw]
  have hCDF := p2m88_source_avram_infimum_cdf Ω P D ψ V hψ hV F A hAX q hq y hy
  simpa only [hVq] using hCDF
