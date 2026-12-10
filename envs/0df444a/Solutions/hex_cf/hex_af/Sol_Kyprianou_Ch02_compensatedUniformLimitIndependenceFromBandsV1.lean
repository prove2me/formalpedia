-- Prove2me | solution 1 for Kyprianou.Ch02.compensatedUniformLimitIndependenceFromBandsV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:35:55.566587+00:00
-- url     : https://prove2.me/submissions/df029483-74af-4732-bd3f-a31e9b544b4e

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_0d.hex_5b.Thm_Kyprianou_Ch02_prmMarkedIntegralMeasurableAmbientV1
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

noncomputable section

/-- The common uniform small-jump limit of processes with independent increments has
independent increments.

Fix a finite monotone partition `t`. The band processes `B_n = compensatedSmallJumpBand P
levyMeasure N (ε n)` converge almost surely and uniformly on the time window to `M`, so each
increment of `M` along the partition is the almost sure limit of the corresponding increment of
`B_n`. Each `B_n` has jointly independent increments, hence its joint law is the product of its
marginal laws. The joint law of the limit increments is the weak limit of the joint laws of the
band increments, while each marginal law is the weak limit of the corresponding band marginal
law. Continuity of the product measure in its factors therefore identifies the joint law of the
limit increments with the product of the marginal laws of the limit increments, which is exactly
`iIndepFun`. -/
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
      ProbabilityTheory.HasIndependentIncrements
        (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε) P) :
    ProbabilityTheory.HasIndependentIncrements M P := by
  intro n t ht
  have ht' : ∀ ⦃a b : Fin (n + 1)⦄, a ≤ b → t a ≤ t b := ht
  have hT : (0 : ℝ≥0) < t (Fin.last n) + 1 := by
    have h1 : ((0 : ℝ≥0) : ℝ) < ((t (Fin.last n) + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_zero, NNReal.coe_add, NNReal.coe_one]
      linarith [NNReal.coe_nonneg (t (Fin.last n))]
    exact NNReal.coe_lt_coe.mp h1
  obtain ⟨ε, hεanti, hεbounds, hεlim, hconv⟩ := huniform (t (Fin.last n) + 1) hT
  have hBmeas : ∀ e : ℝ, MeasurableSet {x : ℝ | e ≤ |x| ∧ |x| < 1} := by
    intro e
    exact (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hbandmeas : ∀ (e : ℝ) (u : ℝ≥0),
      Measurable (fun ω => Kyprianou.compensatedSmallJumpBand P levyMeasure N e u ω) := by
    intro e u
    have hR : MeasurableSet (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ {x : ℝ | e ≤ |x| ∧ |x| < 1}) :=
      MeasurableSet.prod measurableSet_Ioc (hBmeas e)
    have hraw := Kyprianou.Ch02.prmMarkedIntegralMeasurableAmbientV1 P levyMeasure N
      (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ {x : ℝ | e ≤ |x| ∧ |x| < 1}) hR
    have hconst : Measurable (fun _ : Ω =>
        (u : ℝ) * (∫ x in {x : ℝ | e ≤ |x| ∧ |x| < 1}, x ∂levyMeasure)) := measurable_const
    have hthis : Measurable (fun ω =>
        (∫ z in (Set.Ioc (0 : ℝ) (u : ℝ) ×ˢ {x : ℝ | e ≤ |x| ∧ |x| < 1}), z.2 ∂(N.N ω)) -
          (u : ℝ) * (∫ x in {x : ℝ | e ≤ |x| ∧ |x| < 1}, x ∂levyMeasure)) :=
      hraw.sub hconst
    simpa only [Kyprianou.compensatedSmallJumpBand] using hthis
  have hbandinc : ∀ (m : ℕ) (k : Fin n), AEMeasurable
      (ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
        (t k.castSucc) (t k.succ)) P := by
    intro m k
    have h1 := hbandmeas (ε m) (t k.succ)
    have h2 := hbandmeas (ε m) (t k.castSucc)
    have h3 : Measurable (fun ω =>
        ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
          (t k.castSucc) (t k.succ) ω) := by
      simp only [ProbabilityTheory.increment]
      exact h1.sub h2
    exact h3.aemeasurable
  have htle : ∀ (k : Fin n), t k.castSucc ≤ t (Fin.last n) ∧ t k.succ ≤ t (Fin.last n) := by
    intro k
    exact ⟨ht' (Fin.le_last k.castSucc), ht' (Fin.le_last k.succ)⟩
  have hTle : ∀ (k : Fin n),
      t k.castSucc ≤ t (Fin.last n) + 1 ∧ t k.succ ≤ t (Fin.last n) + 1 := by
    intro k
    have h1 : ((t k.castSucc : ℝ≥0) : ℝ) ≤ ((t (Fin.last n) + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, NNReal.coe_one]
      have h2 : ((t k.castSucc : ℝ≥0) : ℝ) ≤ ((t (Fin.last n) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mp (htle k).1
      linarith
    have h2 : ((t k.succ : ℝ≥0) : ℝ) ≤ ((t (Fin.last n) + 1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_add, NNReal.coe_one]
      have h3 : ((t k.succ : ℝ≥0) : ℝ) ≤ ((t (Fin.last n) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mp (htle k).2
      linarith
    exact ⟨NNReal.coe_le_coe.mp h1, NNReal.coe_le_coe.mp h2⟩
  have hconvf : ∀ (k : Fin n), ∀ᵐ ω ∂P,
      Tendsto (fun m =>
          ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
            (t k.castSucc) (t k.succ) ω)
        atTop (nhds (ProbabilityTheory.increment M (t k.castSucc) (t k.succ) ω)) := by
    intro k
    filter_upwards [hconv] with ω hω
    refine Metric.tendsto_atTop.mpr ?_
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by positivity
    obtain ⟨n₀, hn₀⟩ := hω (δ / 3) hδ3
    refine ⟨n₀, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h1 : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m) (t k.succ) ω -
        M (t k.succ) ω| ≤ δ / 3 := le_of_lt (hn₀ m hm (t k.succ) (hTle k).2)
    have h2 : |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m) (t k.castSucc) ω -
        M (t k.castSucc) ω| ≤ δ / 3 := le_of_lt (hn₀ m hm (t k.castSucc) (hTle k).1)
    simp only [ProbabilityTheory.increment]
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  have haeg : ∀ (k : Fin n), AEMeasurable
      (ProbabilityTheory.increment M (t k.castSucc) (t k.succ)) P := by
    intro k
    exact aemeasurable_of_tendsto_metrizable_ae' (μ := P)
      (f := fun m ω =>
        ProbabilityTheory.increment
          (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m)) (t k.castSucc) (t k.succ) ω)
      (g := ProbabilityTheory.increment M (t k.castSucc) (t k.succ))
      (fun m => hbandinc m k) (hconvf k)
  let F : ℕ → Ω → (Fin n → ℝ) := fun m ω => fun k =>
    ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
      (t k.castSucc) (t k.succ) ω
  let G : Ω → (Fin n → ℝ) := fun ω => fun k =>
    ProbabilityTheory.increment M (t k.castSucc) (t k.succ) ω
  have haeF : ∀ m, AEMeasurable (F m) P := by
    intro m
    exact aemeasurable_pi_lambda (fun ω => fun k : Fin n =>
      ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
        (t k.castSucc) (t k.succ) ω) (fun k : Fin n => hbandinc m k)
  have haeG : AEMeasurable G P := by
    exact aemeasurable_pi_lambda (fun ω => fun k : Fin n =>
      ProbabilityTheory.increment M (t k.castSucc) (t k.succ) ω) (fun k : Fin n => haeg k)
  have hall : ∀ k : Fin n, ∀ᵐ ω ∂P,
      Tendsto (fun m => F m ω k) atTop (nhds (G ω k)) := by
    intro k
    filter_upwards [hconvf k] with ω hω
    exact hω
  have hall' : ∀ᵐ ω ∂P, ∀ k : Fin n,
      Tendsto (fun m => F m ω k) atTop (nhds (G ω k)) := by
    classical
    have aux : ∀ (s : Finset (Fin n)), ∀ᵐ ω ∂P, ∀ k ∈ s,
        Tendsto (fun m => F m ω k) atTop (nhds (G ω k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          filter_upwards [] with ω
          intro k hk
          first
          | exact absurd hk (by simp)
          | exact absurd hk (by omega)
      | @insert a s ha ih =>
          filter_upwards [ih, hall a] with ω hω hωa
          intro k hk
          rcases Finset.mem_insert.mp hk with hka | hks
          · subst hka
            exact hωa
          · exact hω k hks
    simpa using aux (Finset.univ : Finset (Fin n))
  have hjoint_ae : ∀ᵐ ω ∂P, Tendsto (fun m => F m ω) atTop (nhds (G ω)) := by
    filter_upwards [hall'] with ω hω
    exact tendsto_pi_nhds.mpr hω
  have hjointInDist : TendstoInDistribution F atTop G (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun m => haeF m) haeG hjoint_ae
  let PMm : ℕ → Fin n → ProbabilityMeasure ℝ := fun m k =>
    ⟨Measure.map (fun ω =>
        ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
          (t k.castSucc) (t k.succ) ω) P,
      Measure.isProbabilityMeasure_map (hbandinc m k)⟩
  let PMg : Fin n → ProbabilityMeasure ℝ := fun k =>
    ⟨Measure.map (fun ω =>
        ProbabilityTheory.increment M (t k.castSucc) (t k.succ) ω) P,
      Measure.isProbabilityMeasure_map (haeg k)⟩
  have hmarg : ∀ (k : Fin n),
      Tendsto (fun m => PMm m k) atTop (nhds (PMg k)) := by
    intro k
    have h1 : TendstoInDistribution
        (fun m => fun ω =>
          ProbabilityTheory.increment
            (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m)) (t k.castSucc) (t k.succ) ω)
        atTop (fun ω => ProbabilityTheory.increment M (t k.castSucc) (t k.succ) ω)
        (fun _ => P) P :=
      tendstoInDistribution_of_ae_tendsto (fun m => hbandinc m k) (haeg k) (hconvf k)
    exact h1.tendsto
  have hmu : Tendsto (fun m => fun k => PMm m k) atTop (nhds (fun k => PMg k)) := by
    refine tendsto_pi_nhds.mpr ?_
    intro k
    exact hmarg k
  have hpi : Tendsto (fun m => ProbabilityMeasure.pi (fun k => PMm m k)) atTop
      (nhds (ProbabilityMeasure.pi (fun k => PMg k))) := by
    exact (ProbabilityMeasure.continuous_pi.continuousAt.tendsto).comp hmu
  let PMjoint : ℕ → ProbabilityMeasure (Fin n → ℝ) := fun m =>
    ⟨Measure.map (F m) P, Measure.isProbabilityMeasure_map (haeF m)⟩
  let PMjointLim : ProbabilityMeasure (Fin n → ℝ) :=
    ⟨Measure.map G P, Measure.isProbabilityMeasure_map haeG⟩
  have hjoint_eq : ∀ m, PMjoint m = ProbabilityMeasure.pi (fun k => PMm m k) := by
    intro m
    apply Subtype.ext
    have hind : iIndepFun (fun k : Fin n =>
        ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
          (t k.castSucc) (t k.succ)) P :=
      hbands (ε m) (hεbounds m).1 (hεbounds m).2 n t ht
    have hpi_eq := (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (β := fun _ => ℝ)
      (f := fun k : Fin n =>
        ProbabilityTheory.increment (Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε m))
          (t k.castSucc) (t k.succ))
      (fun k : Fin n => hbandinc m k)).mp hind
    exact hpi_eq
  have hjoint : Tendsto (fun m => PMjoint m) atTop (nhds PMjointLim) := hjointInDist.tendsto
  have hjoint2 : Tendsto (fun m => PMjoint m) atTop (nhds (ProbabilityMeasure.pi (fun k => PMg k))) := by
    rw [show (fun m => PMjoint m) = (fun m => ProbabilityMeasure.pi (fun k => PMm m k)) from
      funext hjoint_eq]
    exact hpi
  have hfin : PMjointLim = ProbabilityMeasure.pi (fun k => PMg k) :=
    tendsto_nhds_unique hjoint hjoint2
  have hpi_eq2 : Measure.map G P =
      Measure.pi (fun k => Measure.map (fun ω =>
        ProbabilityTheory.increment M (t k.castSucc) (t k.succ) ω) P) := by
    have h := congrArg (fun q : ProbabilityMeasure (Fin n → ℝ) => (q : Measure (Fin n → ℝ))) hfin
    exact h
  have hind2 : iIndepFun (fun k : Fin n =>
      ProbabilityTheory.increment M (t k.castSucc) (t k.succ)) P :=
    (iIndepFun_iff_map_fun_eq_pi_map (μ := P) (β := fun _ => ℝ)
      (f := fun k : Fin n => ProbabilityTheory.increment M (t k.castSucc) (t k.succ))
      (fun k : Fin n => haeg k)).mpr hpi_eq2
  exact hind2