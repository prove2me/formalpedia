-- Prove2me | solution 1 for Kyprianou.Ch04.finiteBandNestedMarkMartingaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:28:04.029879+00:00
-- url     : https://prove2.me/submissions/4a7c4fb2-d8df-4be2-86d0-ab47376f9615

import Theorems.hex_6d.hex_b8.Thm_Kyprianou_Ch04_nestedPoissonRegionFiltrationV1
import Theorems.hex_8d.hex_03.Thm_Kyprianou_Ch02_prmMarkedIntegralMeasurableLocalEvalSigmaV1
import Theorems.hex_5d.hex_20.Thm_Kyprianou_ch02PoissonDisjointRegionsIndependentSigma
import Theorems.hex_ce.hex_ec.Thm_Kyprianou_Ch04_finiteBandCompensatedMeanZeroV1
import Theorems.hex_8e.hex_5c.Thm_Kyprianou_Ch04_finiteBandNestedCompensatedAddV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- At a fixed time, an increasing sequence of finite mark regions yields a martingale by disjoint-region independence and zero-mean compensated increments. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, ν (B i) < ⊤) (hi : ∀ i, Integrable (fun x : ℝ => x) (ν.restrict (B i)))
    (hm : Monotone B) (t : NNReal) :
    let D (B : Set ℝ) (w : Ω) := (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    ∃ G : Filtration ℕ inferInstance, Martingale (fun i => D (B i)) G P := by
  intro D
  let I := Ioc (0:ℝ) (t:ℝ)
  let R (i : ℕ) := I ×ˢ B i
  obtain ⟨G,hG⟩ := Kyprianou.Ch04.nestedPoissonRegionFiltrationV1 P ν N R
    (fun i j hij => Set.prod_mono le_rfl (hm hij))
  have hA (i : ℕ) : StronglyMeasurable[G i] (D (B i)) := by
    rw [hG i]
    exact ((Kyprianou.Ch02.prmMarkedIntegralMeasurableLocalEvalSigmaV1
      P ν N (R i) (measurableSet_Ioc.prod (hB i))).sub measurable_const).stronglyMeasurable
  refine ⟨G,hA,?_⟩
  intro i j hij
  let C := B j \ B i
  have hC : MeasurableSet C := (hB j).diff (hB i)
  have hCs : C ⊆ B j := Set.diff_subset
  have hCf : ν C < ⊤ := (measure_mono hCs).trans_lt (hf j)
  have hiB : IntegrableOn (fun x : ℝ => x) (B j) ν := hi j
  have hCi : IntegrableOn (fun x : ℝ => x) C ν := hiB.mono_set hCs
  obtain ⟨hInt,hMean⟩ := Kyprianou.Ch04.finiteBandCompensatedMeanZeroV1 P ν N C hC hCf hCi t
  have hInti := (Kyprianou.Ch04.finiteBandCompensatedMeanZeroV1 P ν N (B i)
    (hB i) (hf i) (hi i) t).1
  obtain ⟨H,hH⟩ := Kyprianou.Ch04.nestedPoissonRegionFiltrationV1 P ν N
    (fun _ => I ×ˢ C) (fun _ _ _ => le_rfl)
  have hLC : StronglyMeasurable[H 0] (D C) := by
    rw [hH 0]
    exact ((Kyprianou.Ch02.prmMarkedIntegralMeasurableLocalEvalSigmaV1 P ν N
      (I ×ˢ C) (measurableSet_Ioc.prod hC)).sub measurable_const).stronglyMeasurable
  have hdis : Disjoint (I ×ˢ C) (R i) :=
    Set.disjoint_left.mpr fun z hz hw => hz.2.2 hw.2
  have hind : Indep (H 0) (G i) P := by
    rw [hH 0,hG i]
    exact Kyprianou.ch02PoissonDisjointRegionsIndependentSigma P ν N
      (I ×ˢ C) (R i) (measurableSet_Ioc.prod hC) (measurableSet_Ioc.prod (hB i)) hdis
  have hce := condExp_indep_eq (H.le 0) (G.le i) hLC hind
  change (∫ w, D C w ∂P) = 0 at hMean
  have hz : P[D C | G i] =ᵐ[P] (0 : Ω → ℝ) := by
    rw [hMean] at hce
    exact hce
  have he : D (B j) =ᵐ[P] D (B i) + D C := Kyprianou.Ch04.finiteBandNestedCompensatedAddV1 P ν N
    (B i) (B j) (hB i) (hB j) (hm hij) (hf j) (hi j) t
  refine (condExp_congr_ae he).trans ((condExp_add hInti hInt (G i)).trans ?_)
  rw [condExp_of_stronglyMeasurable (G.le i) (hA i) hInti]
  filter_upwards [hz] with w hw
  change D (B i) w + P[D C | G i] w = D (B i) w
  rw [hw,Pi.zero_apply,add_zero]
