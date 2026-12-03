-- Prove2me | solution 1 for zeroKillingPRMFromLinkedCouplingAndPointsV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T07:21:40.446732+00:00
-- url     : https://prove2.me/submissions/7e7f229c-56aa-4488-89ae-053a7acae801

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Mathlib.Probability.Independence.Basic
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term)
    (hPoints : SimpleExcursionConfiguration P life config)
    (hConfig : Measurable config) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (n : Measure ExcursionMarkV2)
    (Q : Measure (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hQ : IsProbabilityMeasure Q)
    (hPRM : @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8
      (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2))
      (NNReal × ExcursionMarkV2) inferInstance inferInstance Q hQ
      ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n)
      (fun z => z.1))
    (hRestrict : ∀ᵐ z ∂Q,
      z.2.2.2 = z.1.restrict
        {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1})
    (hMap : Measure.map (fun w => (life w, term w, config w)) P =
      Measure.map (fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
        Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2) Q)
    (hq : q = 0) :
    ∃ N : Omega → Measure (NNReal × ExcursionMarkV2),
      (∀ᵐ w ∂P, N w = config w) ∧
      Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
        ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N := by
  subst q
  classical
  let W := WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)
  let m := (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))).prod n
  let a : Omega → W := fun w => (life w, term w, config w)
  have ha : Measurable a := hLife.prodMk (hTerm.prodMk hConfig)
  letI : IsProbabilityMeasure _ := hQ
  have hSat : ∀ᵐ w ∂P, life w = ⊤ := by
    have hEach (k : Nat) : ∀ᵐ w ∂P, ((k : NNReal) : WithTop NNReal) < life w := by
      apply ae_iff.mpr
      have hSet : MeasurableSet {w | ((k : NNReal) : WithTop NNReal) < life w} :=
        measurableSet_lt measurable_const hLife
      change P ({w | ((k : NNReal) : WithTop NNReal) < life w}ᶜ) = 0
      rw [measure_compl hSet (measure_ne_top _ _)]
      rw [hSurv (k : NNReal)]
      simp
    have hAll := ae_all_iff.mpr hEach
    filter_upwards [hAll] with w hw
    by_contra hh
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hh
    obtain ⟨k,hk⟩ := exists_nat_gt v
    exact (not_lt_of_ge hk.le) (WithTop.coe_lt_coe.mp (hv ▸ hw k))
  have hStateP : ∀ᵐ y ∂(Measure.map a P), (y : W).1 = ⊤ :=
    (ae_map_iff ha.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)).mpr hSat
  rw [hMap] at hStateP
  have hSatQ : ∀ᵐ z ∂Q, z.2.1 = ⊤ :=
    ae_of_ae_map measurable_snd.aemeasurable hStateP
  have hEq : ∀ᵐ z ∂Q, z.2.2.2 = z.1 := by
    filter_upwards [hSatQ,hRestrict] with z htop he
    have hu : {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < ⊤} = univ := by
      ext a
      exact iff_true_intro (WithTop.coe_lt_top a.1)
    rw [he,htop,hu,Measure.restrict_univ]
  let b : W → Measure (NNReal × ExcursionMarkV2) := fun y => y.2.2
  have hb : Measurable b := measurable_snd.comp measurable_snd
  have hLaw : Measure.map config P = Measure.map (fun z => z.1) Q := by
    calc
      _ = Measure.map b (Measure.map a P) := (Measure.map_map hb ha).symm
      _ = Measure.map b (Measure.map (fun z => z.2) Q) := congrArg (Measure.map b) hMap
      _ = Measure.map (fun z => z.2.2.2) Q := Measure.map_map hb measurable_snd
      _ = _ := Measure.map_congr hEq
  have hTest (S : Set (Measure (NNReal × ExcursionMarkV2))) (hS : MeasurableSet S) :
      P (config ⁻¹' S) = Q ((fun z => z.1) ⁻¹' S) := by
    rw [← Measure.map_apply hConfig hS, hLaw, Measure.map_apply measurable_fst hS]
  have hEval (A : Set (NNReal × ExcursionMarkV2)) (hA : MeasurableSet A) :
      Measure.map (fun w => config w A) P = Measure.map (fun z => z.1 A) Q := by
    have he : Measurable (fun x : Measure (NNReal × ExcursionMarkV2) => x A) :=
      Measure.measurable_coe hA
    calc
      _ = _ := (Measure.map_map he hConfig).symm
      _ = _ := congrArg (Measure.map (fun x : Measure (NNReal × ExcursionMarkV2) => x A)) hLaw
      _ = _ := Measure.map_map he measurable_fst
  refine ⟨config,Filter.Eventually.of_forall (fun _ => rfl),⟨?_,?_⟩⟩
  · refine ⟨fun A hA => (Measure.measurable_coe hA).comp hConfig, ?_, ?_, ?_, ?_⟩
    · intro A hA hm
      have he : MeasurableSet {x : Measure (NNReal × ExcursionMarkV2) | ∃ k : Nat, x A = ↑k} := by
        rw [show {x : Measure (NNReal × ExcursionMarkV2) | ∃ k : Nat, x A = ↑k} =
          ⋃ k : Nat, {x : Measure (NNReal × ExcursionMarkV2) | x A = ↑k} by ext x; simp]
        exact MeasurableSet.iUnion (fun k => measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const)
      rw [ae_iff]
      exact (hTest _ he.compl).trans (ae_iff.mp (hPRM.1.2.1 A hA hm))
    · intro A hA hm
      exact (hEval A hA).trans (hPRM.1.2.2.1 A hA hm)
    · intro A hA hm
      have he : MeasurableSet {x : Measure (NNReal × ExcursionMarkV2) | x A = ⊤} :=
        measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
      rw [ae_iff]
      exact (hTest _ he.compl).trans (ae_iff.mp (hPRM.1.2.2.2.1 A hA hm))
    · intro ι hι A hA hd
      let e (i : ι) (x : Measure (NNReal × ExcursionMarkV2)) := x (A i)
      have hme (i : ι) : Measurable (e i) := Measure.measurable_coe (hA i)
      have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hPRM.1.2.2.2.2 A hA hd)
      apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro I sets hsets
      let S := ⋂ i ∈ I, (e i) ⁻¹' sets i
      have hS : MeasurableSet S := by
        change MeasurableSet (⋂ i ∈ I, (e i) ⁻¹' sets i)
        exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun hi => hme i (hsets i hi)))
      have hLp : config ⁻¹' S = ⋂ i ∈ I, (fun w => config w (A i)) ⁻¹' sets i := by
        ext a
        simp [S,e]
      have hRq : (fun z : Measure (NNReal × ExcursionMarkV2) × W => z.1) ⁻¹' S = ⋂ i ∈ I, (fun z => z.1 (A i)) ⁻¹' sets i := by
        ext a
        simp [S,e]
      rw [← hLp,hTest S hS,hRq,hi I hsets]
      apply Finset.prod_congr rfl
      intro i hi
      exact (hTest ((e i) ⁻¹' sets i) (hme i (hsets i hi))).symm
  · filter_upwards [hPoints] with w hw
    obtain ⟨B,_,_,_,hB,_⟩ := hw
    intro S hS
    rw [hB, Measure.sum_apply _ hS]
    simp_rw [Measure.dirac_apply' _ hS]
    let A : Set B := {b | (b : NNReal × ExcursionMarkV2) ∈ S}
    change (∃ k : Nat, (∑' a : B, A.indicator (fun _ => (1 : ENNReal)) a) = ↑k) ∨
      (∑' a : B, A.indicator (fun _ => (1 : ENNReal)) a) = ⊤
    rw [← tsum_subtype]
    by_cases hfin : A.Finite
    · letI := hfin.fintype
      left
      exact ⟨Fintype.card A, by simp [tsum_fintype]⟩
    · letI := Set.Infinite.to_subtype (Set.not_finite.mp hfin)
      right
      simp [ENNReal.tsum_const]

