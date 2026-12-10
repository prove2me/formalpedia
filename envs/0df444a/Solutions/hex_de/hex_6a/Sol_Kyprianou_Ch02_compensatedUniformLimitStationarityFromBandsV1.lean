-- Prove2me | solution 1 for Kyprianou.Ch02.compensatedUniformLimitStationarityFromBandsV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T00:36:05.145629+00:00
-- url     : https://prove2.me/submissions/4ab7bf35-a795-4d08-9f1e-bb34028c0c73

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

noncomputable section

/-- The uniform limit of processes with stationary increments has stationary increments.

The process `M` is, almost surely and uniformly on compact time intervals, the pointwise limit of
the compensated small-jump band processes `compensatedSmallJumpBand P levyMeasure N (ε n)` as
`ε n → 0`.  Each band process has stationary increments by hypothesis, so the increments of `M` are
the limits of the increments of the band processes; their laws converge weakly, and every band
increment has the law of the increment at time `0`, so the limit increments do too.

Only the `Measure.map` description of `IdentDistrib` is used: the pushforward of `P` along the
increment is the same for the limit and for the bands. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ))
    (hbands : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ProbabilityTheory.HasStationaryIncrements
        (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε) P) :
    ProbabilityTheory.HasStationaryIncrements M P
    := by
  intro s h
  have hT : (0 : ℝ≥0) < s + h + 1 := by
    have h1 : ((0 : ℝ≥0) : ℝ) < ((s + h + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_zero, NNReal.coe_add, NNReal.coe_one]
      linarith [NNReal.coe_nonneg s, NNReal.coe_nonneg h]
    exact NNReal.coe_lt_coe.mp h1
  obtain ⟨ε, hεanti, hεbounds, hεlim, hconv⟩ := huniform (s + h + 1) hT
  have hstat : ∀ n : ℕ,
      IdentDistrib
        (ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) s (s + h))
        (ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) 0 h) P P := by
    intro n
    have h1 := hbands (ε n) (hεbounds n).1 (hεbounds n).2
    exact h1 s h
  have hsh : (s + h : ℝ≥0) ≤ s + h + 1 := by
    have h1 : ((s + h : ℝ≥0) : ℝ) ≤ ((s + h + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, NNReal.coe_one]
      linarith
    exact NNReal.coe_le_coe.mp h1
  have hsT : (s : ℝ≥0) ≤ s + h + 1 := by
    have h1 : ((s : ℝ≥0) : ℝ) ≤ ((s + h + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, NNReal.coe_one]
      linarith [NNReal.coe_nonneg h]
    exact NNReal.coe_le_coe.mp h1
  have hhT : (h : ℝ≥0) ≤ s + h + 1 := by
    have h1 : ((h : ℝ≥0) : ℝ) ≤ ((s + h + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, NNReal.coe_one]
      linarith [NNReal.coe_nonneg s]
    exact NNReal.coe_le_coe.mp h1
  have h0T : (0 : ℝ≥0) ≤ s + h + 1 := bot_le
  have hae_f : ∀ᵐ ω ∂P,
      Tendsto (fun n =>
          ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) s (s + h) ω)
        atTop (nhds (ProbabilityTheory.increment M s (s + h) ω)) := by
    filter_upwards [hconv] with ω hω
    refine Metric.tendsto_atTop.mpr ?_
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by positivity
    obtain ⟨n₀, hn₀⟩ := hω (δ / 3) hδ3
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) (s + h) ω -
        M (s + h) ω| ≤ δ / 3 := le_of_lt (hn₀ n hn (s + h) hsh)
    have h2 : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) s ω -
        M s ω| ≤ δ / 3 := le_of_lt (hn₀ n hn s hsT)
    simp only [ProbabilityTheory.increment]
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  have hae_g : ∀ᵐ ω ∂P,
      Tendsto (fun n =>
          ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) 0 h ω)
        atTop (nhds (ProbabilityTheory.increment M 0 h ω)) := by
    filter_upwards [hconv] with ω hω
    refine Metric.tendsto_atTop.mpr ?_
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by positivity
    obtain ⟨n₀, hn₀⟩ := hω (δ / 3) hδ3
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) h ω -
        M h ω| ≤ δ / 3 := le_of_lt (hn₀ n hn h hhT)
    have h2 : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) 0 ω -
        M 0 ω| ≤ δ / 3 := le_of_lt (hn₀ n hn 0 h0T)
    simp only [ProbabilityTheory.increment]
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  have haef_f : AEMeasurable (ProbabilityTheory.increment M s (s + h)) P :=
    aemeasurable_of_tendsto_metrizable_ae' (μ := P)
      (f := fun n ω =>
        ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) s (s + h) ω)
      (g := ProbabilityTheory.increment M s (s + h))
      (fun n => (hstat n).aemeasurable_fst) hae_f
  have haef_g : AEMeasurable (ProbabilityTheory.increment M 0 h) P :=
    aemeasurable_of_tendsto_metrizable_ae' (μ := P)
      (f := fun n ω =>
        ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) 0 h ω)
      (g := ProbabilityTheory.increment M 0 h)
      (fun n => (hstat n).aemeasurable_snd) hae_g
  have hconvf : TendstoInDistribution
      (fun n => ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) s (s + h))
      atTop (ProbabilityTheory.increment M s (s + h)) (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun n => (hstat n).aemeasurable_fst) haef_f hae_f
  have hconvg : TendstoInDistribution
      (fun n => ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) 0 h)
      atTop (ProbabilityTheory.increment M 0 h) (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun n => (hstat n).aemeasurable_snd) haef_g hae_g
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨Measure.map (ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) s (s + h)) P,
      Measure.isProbabilityMeasure_map ((hstat n).aemeasurable_fst)⟩
  let νs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨Measure.map (ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n)) 0 h) P,
      Measure.isProbabilityMeasure_map ((hstat n).aemeasurable_snd)⟩
  have hseq : μs = νs := by
    funext n
    apply Subtype.ext
    exact (hstat n).map_eq
  let L1 : ProbabilityMeasure ℝ :=
    ⟨Measure.map (ProbabilityTheory.increment M s (s + h)) P, Measure.isProbabilityMeasure_map haef_f⟩
  let L2 : ProbabilityMeasure ℝ :=
    ⟨Measure.map (ProbabilityTheory.increment M 0 h) P, Measure.isProbabilityMeasure_map haef_g⟩
  have hT1 : Tendsto μs atTop (nhds L1) := by
    simpa [μs, L1] using hconvf.tendsto
  have hT2 : Tendsto νs atTop (nhds L2) := by
    simpa [νs, L2] using hconvg.tendsto
  have hT2' : Tendsto μs atTop (nhds L2) := by
    rw [hseq]
    exact hT2
  have hlim : L1 = L2 := tendsto_nhds_unique hT1 hT2'
  refine {
    aemeasurable_fst := haef_f
    aemeasurable_snd := haef_g
    map_eq := by
      have hh := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) hlim
      exact hh
  }
