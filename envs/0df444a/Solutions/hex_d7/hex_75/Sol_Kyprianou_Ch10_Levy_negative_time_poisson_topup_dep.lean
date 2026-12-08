-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.negative_time_poisson_topup_dep
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T02:16:04.343159+00:00
-- url     : https://prove2.me/submissions/b49afa75-8dbe-4802-ad5f-93858833f449

import Theorems.hex_b2.hex_1b.Thm_Kyprianou_Ch10_Levy_quantile_transport
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped Topology NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.solution
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {U : ℕ → Ω₀ → ℝ}
    (hUmeas : ∀ n, Measurable (U n))
    (hUindep : ProbabilityTheory.iIndepFun U P)
    (hUlaw : ∀ n, ProbabilityTheory.HasLaw (U n)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    (hUN : ProbabilityTheory.Indep
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)
      (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ Kneg : ℕ → Ω₀ → ℕ, ∃ Y : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      (∀ k, Measurable (Kneg k)) ∧
      (∀ k n, Measurable (Y k n)) ∧
      (∀ k, ProbabilityTheory.HasLaw (Kneg k)
        (ProbabilityTheory.poissonMeasure
          ((((volume : Measure ℝ).prod ν)
            ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))).toNNReal) P) ∧
      (∀ k n, ProbabilityTheory.HasLaw (Y k n)
        ((if (((volume : Measure ℝ).prod ν)
              ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
                ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) = 0
         then Measure.dirac (0, 0)
         else ((((volume : Measure ℝ).prod ν)
              ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
                ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)))⁻¹ •
           ((volume : Measure ℝ).prod ν).restrict
             ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
               ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))) P) ∧
      ProbabilityTheory.iIndepFun Kneg P ∧
      ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ => Y p.1 p.2) P ∧
      ProbabilityTheory.Indep
        (⨆ k : ℕ, MeasurableSpace.comap (Kneg k) inferInstance)
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (Y p.1 p.2) inferInstance) P ∧
      ProbabilityTheory.Indep
        (⨆ k : ℕ, MeasurableSpace.comap (Kneg k) inferInstance)
        (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
          MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P ∧
      ProbabilityTheory.Indep
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (Y p.1 p.2) inferInstance)
        (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
          MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P ∧
      (∀ k, Measurable[⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance] (Kneg k)) ∧
      (∀ k n, Measurable[⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance] (Y k n)) := by
  -- Abbreviations: V is the product measure, S k the negative-time part of piece k,
  -- m k its mass, lam k the Poisson rate, neglaw k the normalized negative-time law.
  set V : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod ν with hVdef
  set S : ℕ → Set (ℝ × ℝ) := fun k =>
    (Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩ ProbabilityTheory.prmPiece V k with hSdef
  set m : ℕ → ℝ≥0∞ := fun k => V (S k) with hmdef
  set lam : ℕ → ℝ≥0 := fun k => (m k).toNNReal with hlamdef
  set neglaw : ℕ → Measure (ℝ × ℝ) := fun k =>
    if m k = 0 then Measure.dirac (0, 0)
    else (m k)⁻¹ • V.restrict (S k) with hneglawdef
  -- The negative-time part of a piece has finite mass.
  have hmfin : ∀ k, m k ≠ ⊤ := by
    intro k
    show V (S k) ≠ ⊤
    exact ne_top_of_le_ne_top
      (ProbabilityTheory.measure_prmPiece_lt_top (m := V) (k := k)).ne
      (measure_mono Set.inter_subset_right)
  -- Each negative-time law is a probability measure.
  have hneglawprob : ∀ k, IsProbabilityMeasure (neglaw k) := by
    intro k
    by_cases h0 : m k = 0
    · have e : neglaw k = Measure.dirac (0, 0) := by
        show (if m k = 0 then Measure.dirac (0, 0)
          else (m k)⁻¹ • V.restrict (S k)) = Measure.dirac (0, 0)
        exact if_pos h0
      rw [e]; infer_instance
    · have e : neglaw k = (m k)⁻¹ • V.restrict (S k) := by
        show (if m k = 0 then Measure.dirac (0, 0)
          else (m k)⁻¹ • V.restrict (S k)) = (m k)⁻¹ • V.restrict (S k)
        exact if_neg h0
      rw [e]
      refine ⟨?_⟩
      rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel h0 (hmfin k)
  -- Borel isomorphism ℝ × ℝ ≃ᵐ ℝ (O1 H2 / U3 precedent).
  have hnc1 : ¬ Countable (ℝ × ℝ) := by
    have hinj : Function.Injective (fun t : ℝ => (t, (0 : ℝ))) := by
      intro a b h
      exact congrArg Prod.fst h
    exact (hinj.uncountable).not_countable
  have hnc2 : ¬ Countable ℝ := (inferInstance : Uncountable ℝ).not_countable
  set e : ℝ × ℝ ≃ᵐ ℝ :=
    PolishSpace.measurableEquivOfNotCountable hnc1 hnc2 with hedef
  -- Q1 transports for the negative-time laws, through e.
  have hQY : ∀ k, ∃ Q : ℝ → ℝ, Measurable Q ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q = (neglaw k).map e := by
    intro k
    haveI : IsProbabilityMeasure (neglaw k) := hneglawprob k
    haveI : IsProbabilityMeasure ((neglaw k).map e) :=
      MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    exact Kyprianou.Ch10.Levy.quantile_transport ((neglaw k).map e)
  choose QY hQYmeas hQYmap using hQY
  set g : ℕ → ℝ → ℝ × ℝ := fun k => e.symm ∘ QY k with hgdef
  have hgmeas : ∀ k, Measurable (g k) := fun k =>
    e.symm.measurable.comp (hQYmeas k)
  -- The Poisson CDF at rate `lam k` and its quantile.
  set F : ℕ → ℕ → ℝ := fun k n =>
    ((ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic n)).toReal with hFdef
  have hFmono : ∀ k, Monotone (F k) := by
    intro k a b hab
    show ((ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic a)).toReal ≤
      ((ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic b)).toReal
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.mpr hab))
  have hF01 : ∀ k n, 0 ≤ F k n ∧ F k n ≤ 1 := by
    intro k n
    constructor
    · exact ENNReal.toReal_nonneg
    · show ((ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic n)).toReal ≤ 1
      have hle : (ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic n) ≤ 1 := by
        calc (ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic n)
            ≤ (ProbabilityTheory.poissonMeasure (lam k)) Set.univ :=
              measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
      rwa [ENNReal.toReal_one] at h
  have hFlim : ∀ k, Filter.Tendsto (F k) Filter.atTop (𝓝 1) := by
    intro k
    have hmono : Monotone (fun n : ℕ => Set.Iic n) :=
      fun a b hab => Set.Iic_subset_Iic.mpr hab
    have hUnion : (⋃ n : ℕ, Set.Iic n) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro m
      simp only [Set.mem_iUnion, Set.mem_Iic]
      exact ⟨m, le_refl m⟩
    have h1 : Filter.Tendsto
        (fun n : ℕ => (ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic n))
        Filter.atTop (𝓝 1) := by
      have h := MeasureTheory.tendsto_measure_iUnion_atTop
        (μ := ProbabilityTheory.poissonMeasure (lam k)) hmono
      rwa [hUnion, measure_univ] at h
    have h2 : Filter.Tendsto
        (fun n : ℕ => ((ProbabilityTheory.poissonMeasure (lam k)) (Set.Iic n)).toReal)
        Filter.atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    rwa [ENNReal.toReal_one] at h2
  have hex : ∀ k, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ n : ℕ, u ≤ F k n := by
    intro k u hu
    have hlim := (hFlim k).eventually (Ioi_mem_nhds hu.2)
    obtain ⟨n, hn⟩ := hlim.exists
    exact ⟨n, le_of_lt hn⟩
  set q : ℕ → ℝ → ℕ := fun k u =>
    if hu : u ∈ Set.Ioo (0 : ℝ) 1 then Nat.find (hex k u hu) else 0 with hqdef
  have hqval : ∀ k u (hu : u ∈ Set.Ioo (0 : ℝ) 1),
      q k u = Nat.find (hex k u hu) := by
    intro k u hu
    show (if h : u ∈ Set.Ioo (0 : ℝ) 1 then Nat.find (hex k u h) else 0)
      = Nat.find (hex k u hu)
    exact dif_pos hu
  have hqspec : ∀ k u (hu : u ∈ Set.Ioo (0 : ℝ) 1), u ≤ F k (q k u) := by
    intro k u hu
    rw [hqval k u hu]
    exact Nat.find_spec (hex k u hu)
  have hqmin : ∀ k u (hu : u ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ},
      u ≤ F k n → q k u ≤ n := by
    intro k u hu n hn
    rw [hqval k u hu]
    exact Nat.find_min' (hex k u hu) hn
  have hqchar : ∀ k u (hu : u ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ),
      q k u ≤ n ↔ u ≤ F k n := by
    intro k u hu n
    constructor
    · intro h
      calc u ≤ F k (q k u) := hqspec k u hu
        _ ≤ F k n := hFmono k h
    · intro h
      exact hqmin k u hu h
  have hqpre : ∀ k n, q k ⁻¹' Set.Iic n
      = (Set.Iic (F k n) ∩ Set.Ioo (0 : ℝ) 1) ∪ (Set.Ioo (0 : ℝ) 1)ᶜ := by
    intro k n
    ext u
    constructor
    · intro h
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · left
        exact ⟨(hqchar k u hu n).mp h, hu⟩
      · right
        exact hu
    · intro h
      rcases h with ⟨h1, hu⟩ | hu
      · exact (hqchar k u hu n).mpr h1
      · show q k u ≤ n
        have h0 : q k u = 0 := by
          show (if h : u ∈ Set.Ioo (0 : ℝ) 1 then Nat.find (hex k u h) else 0) = 0
          exact dif_neg hu
        rw [h0]
        exact Nat.zero_le n
  have hqmeas : ∀ k, Measurable (q k) := by
    intro k
    apply measurable_of_Iic
    intro n
    rw [hqpre k n]
    exact ((measurableSet_Iic.inter measurableSet_Ioo).union
      measurableSet_Ioo.compl)
  -- Law of Kneg k: the discrete Poisson quantile of the even uniform.
  have hKlaw : ∀ k, ProbabilityTheory.HasLaw (q k ∘ U (2 * k))
      (ProbabilityTheory.poissonMeasure (lam k)) P := by
    intro k
    have hmeas : Measurable (q k ∘ U (2 * k)) := (hqmeas k).comp (hUmeas _)
    haveI : IsProbabilityMeasure (P.map (q k ∘ U (2 * k))) :=
      MeasureTheory.Measure.isProbabilityMeasure_map hmeas.aemeasurable
    refine ⟨hmeas.aemeasurable, ?_⟩
    apply MeasureTheory.Measure.ext_of_Iic
    intro n
    have hLHS : P.map (q k ∘ U (2 * k)) (Set.Iic n)
        = P ((U (2 * k)) ⁻¹' (q k ⁻¹' Set.Iic n)) := by
      rw [MeasureTheory.Measure.map_apply hmeas measurableSet_Iic,
        Set.preimage_comp]
    have hA : ((Set.Iic (F k n) ∩ Set.Ioo (0 : ℝ) 1) ∪ (Set.Ioo (0 : ℝ) 1)ᶜ)
        ∩ Set.Ioo (0 : ℝ) 1
        = Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (F k n) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Iic,
        Set.mem_compl_iff]
      constructor
      · rintro ⟨⟨h2, -⟩ | h2, ⟨h0, h1⟩⟩
        · exact ⟨⟨h0, h1⟩, h2⟩
        · exact absurd ⟨h0, h1⟩ h2
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨Or.inl ⟨h2, ⟨h0, h1⟩⟩, ⟨h0, h1⟩⟩
    have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (F k n))
        = ENNReal.ofReal (F k n) := by
      by_cases h1 : F k n = 1
      · rw [h1]
        have : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic]
          constructor
          · rintro ⟨h, -⟩
            exact h
          · intro h
            exact ⟨h, le_of_lt h.2⟩
        rw [this, Real.volume_Ioo, ENNReal.ofReal_one]
        simp
      · have hlt : F k n < 1 := lt_of_le_of_ne (hF01 k n).2 h1
        have hpos : 0 ≤ F k n := (hF01 k n).1
        have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (F k n) = Set.Ioc (0 : ℝ) (F k n) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · rintro ⟨⟨h0, h1⟩, h2⟩
            exact ⟨h0, h2⟩
          · rintro ⟨h0, h2⟩
            exact ⟨⟨h0, lt_of_le_of_lt h2 hlt⟩, h2⟩
        rw [hset, Real.volume_Ioc, ENNReal.ofReal_sub _ le_rfl]
        simp
    rw [hLHS, hqpre k n]
    rw [← MeasureTheory.Measure.map_apply (hUmeas _)
      ((measurableSet_Iic.inter measurableSet_Ioo).union measurableSet_Ioo.compl),
      (hUlaw _).map_eq,
      MeasureTheory.Measure.restrict_apply
        ((measurableSet_Iic.inter measurableSet_Ioo).union measurableSet_Ioo.compl),
      hA, hvol]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  -- Law of Y k n: transport of the negative-time law through the odd uniform.
  have hYlaw : ∀ k n, ProbabilityTheory.HasLaw (g k ∘ U (2 * Nat.pair k n + 1))
      (neglaw k) P := by
    intro k n
    refine ⟨((hgmeas k).comp (hUmeas _)).aemeasurable, ?_⟩
    have h1 : P.map (g k ∘ U (2 * Nat.pair k n + 1))
        = (P.map (U (2 * Nat.pair k n + 1))).map (g k) :=
      (MeasureTheory.Measure.map_map (hgmeas k) (hUmeas _)).symm
    rw [h1, (hUlaw _).map_eq]
    have h2 : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (g k)
        = ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (QY k)).map e.symm :=
      (MeasureTheory.Measure.map_map e.symm.measurable (hQYmeas k)).symm
    rw [h2, hQYmap k]
    have hee : e.symm ∘ e = id := funext fun x => e.symm_apply_apply x
    rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable, hee,
      MeasureTheory.Measure.map_id]
  -- Independence of the Kneg block (even uniforms).
  have hKindep : ProbabilityTheory.iIndepFun (fun k => q k ∘ U (2 * k)) P := by
    have hev : Function.Injective (fun k : ℕ => 2 * k) := by
      intro a b h
      dsimp only at h
      omega
    exact (hUindep.precomp hev).comp (fun k => q k) (fun k => hqmeas k)
  -- Independence of the Y block (odd uniforms, pair-reindexed).
  have hYindep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ => g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) P := by
    have hodd : Function.Injective
        (fun p : ℕ × ℕ => 2 * Nat.pair p.1 p.2 + 1) := by
      intro p q h
      dsimp only at h
      have h2 : Nat.pair p.1 p.2 = Nat.pair q.1 q.2 := by omega
      have h3 := congrArg Nat.unpair h2
      rw [Nat.unpair_pair, Nat.unpair_pair] at h3
      exact Prod.ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)
    exact (hUindep.precomp hodd).comp (fun p => g p.1) (fun p => hgmeas p.1)
  -- Comap bounds for the two blocks and for each block against σ(U).
  have hleK : (⨆ k : ℕ, MeasurableSpace.comap (q k ∘ U (2 * k)) inferInstance) ≤
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) := by
    apply iSup_le
    intro k
    exact le_trans
      (MeasurableSpace.comap_le_comap_of_eq_comp (q k) (hqmeas k)
        (rfl : (q k ∘ U (2 * k)) = q k ∘ U (2 * k)))
      (le_iSup (fun n => MeasurableSpace.comap (U n) inferInstance) (2 * k))
  have hleY : (⨆ p : ℕ × ℕ,
      MeasurableSpace.comap (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) inferInstance) ≤
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) := by
    apply iSup_le
    intro p
    exact le_trans
      (MeasurableSpace.comap_le_comap_of_eq_comp (g p.1) (hgmeas p.1)
        (rfl : (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) = g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)))
      (le_iSup (fun n => MeasurableSpace.comap (U n) inferInstance)
        (2 * Nat.pair p.1 p.2 + 1))
  -- Per-function dependence bounds (the DEP conjuncts): each Kneg k / Y k n
  -- is measurable w.r.t. the input-uniform σ-algebra. From hleK / hleY via
  -- `measurable_iff_comap_le` and the single-coordinate `le_iSup`.
  have hbK : ∀ k, Measurable[⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance]
      (q k ∘ U (2 * k)) := by
    intro k
    rw [measurable_iff_comap_le]
    exact le_trans
      (le_iSup (fun k => MeasurableSpace.comap (q k ∘ U (2 * k)) inferInstance) k)
      hleK
  have hbY : ∀ k n, Measurable[⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance]
      (g k ∘ U (2 * Nat.pair k n + 1)) := by
    intro k n
    rw [measurable_iff_comap_le]
    exact le_trans
      (le_iSup (fun p : ℕ × ℕ =>
        MeasurableSpace.comap (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) inferInstance) (k, n))
      hleY
  have hleK' : (⨆ k : ℕ, MeasurableSpace.comap (q k ∘ U (2 * k)) inferInstance) ≤
      (⨆ i ∈ Set.range (fun k : ℕ => 2 * k),
        MeasurableSpace.comap (U i) inferInstance) := by
    apply iSup_le
    intro k
    calc MeasurableSpace.comap (q k ∘ U (2 * k)) inferInstance
        ≤ MeasurableSpace.comap (U (2 * k)) inferInstance :=
          MeasurableSpace.comap_le_comap_of_eq_comp (q k) (hqmeas k)
            (rfl : (q k ∘ U (2 * k)) = q k ∘ U (2 * k))
      _ ≤ ⨆ i ∈ Set.range (fun k : ℕ => 2 * k),
            MeasurableSpace.comap (U i) inferInstance :=
          le_trans
            (le_iSup (fun _ : 2 * k ∈ Set.range (fun k : ℕ => 2 * k) =>
              MeasurableSpace.comap (U (2 * k)) inferInstance)
              (⟨k, rfl⟩ : 2 * k ∈ Set.range (fun k : ℕ => 2 * k)))
            (le_iSup (fun i => ⨆ _ : i ∈ Set.range (fun k : ℕ => 2 * k),
              MeasurableSpace.comap (U i) inferInstance) (2 * k))
  have hleY' : (⨆ p : ℕ × ℕ,
      MeasurableSpace.comap (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) inferInstance) ≤
      (⨆ i ∈ Set.range (fun n : ℕ => 2 * n + 1),
        MeasurableSpace.comap (U i) inferInstance) := by
    apply iSup_le
    intro p
    calc MeasurableSpace.comap (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) inferInstance
        ≤ MeasurableSpace.comap (U (2 * Nat.pair p.1 p.2 + 1)) inferInstance :=
          MeasurableSpace.comap_le_comap_of_eq_comp (g p.1) (hgmeas p.1)
            (rfl : (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) = g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1))
      _ ≤ ⨆ i ∈ Set.range (fun n : ℕ => 2 * n + 1),
            MeasurableSpace.comap (U i) inferInstance :=
          le_trans
            (le_iSup (fun _ : 2 * Nat.pair p.1 p.2 + 1 ∈
                Set.range (fun n : ℕ => 2 * n + 1) =>
              MeasurableSpace.comap (U (2 * Nat.pair p.1 p.2 + 1)) inferInstance)
              (⟨Nat.pair p.1 p.2, rfl⟩ :
                2 * Nat.pair p.1 p.2 + 1 ∈ Set.range (fun n : ℕ => 2 * n + 1)))
            (le_iSup (fun i => ⨆ _ : i ∈ Set.range (fun n : ℕ => 2 * n + 1),
              MeasurableSpace.comap (U i) inferInstance)
              (2 * Nat.pair p.1 p.2 + 1))
  have hKY : ProbabilityTheory.Indep
      (⨆ k : ℕ, MeasurableSpace.comap (q k ∘ U (2 * k)) inferInstance)
      (⨆ p : ℕ × ℕ,
        MeasurableSpace.comap (g p.1 ∘ U (2 * Nat.pair p.1 p.2 + 1)) inferInstance) P := by
    have hUii : ProbabilityTheory.iIndep
        (fun n => MeasurableSpace.comap (U n) inferInstance) P := hUindep.iIndep
    have hST : Disjoint (Set.range (fun k : ℕ => 2 * k))
        (Set.range (fun n : ℕ => 2 * n + 1)) := by
      rw [Set.disjoint_left]
      rintro x ⟨k, rfl⟩ ⟨n, hn⟩
      dsimp only at hn
      omega
    have hdisj := ProbabilityTheory.indep_iSup_of_disjoint
      (m := fun n => MeasurableSpace.comap (U n) inferInstance)
      (fun i => (hUmeas i).comap_le) hUii hST
    exact ProbabilityTheory.indep_of_indep_of_le hdisj hleK' hleY'
  -- Assemble the witnesses.
  refine ⟨fun k => q k ∘ U (2 * k), fun k n => g k ∘ U (2 * Nat.pair k n + 1),
    fun k => (hqmeas k).comp (hUmeas _),
    fun k n => (hgmeas k).comp (hUmeas _),
    fun k => hKlaw k, fun k n => hYlaw k n, hKindep, hYindep, hKY,
    ProbabilityTheory.indep_of_indep_of_le hUN hleK le_rfl,
    ProbabilityTheory.indep_of_indep_of_le hUN hleY le_rfl,
    fun k => hbK k, fun k n => hbY k n⟩

end Levy
end Ch10
end Kyprianou
