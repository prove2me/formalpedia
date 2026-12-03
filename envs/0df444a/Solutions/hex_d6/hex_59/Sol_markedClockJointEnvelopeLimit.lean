-- Prove2me | solution 1 for markedClockJointEnvelopeLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:26:59.947474+00:00
-- url     : https://prove2.me/submissions/44626bc1-ce70-4934-bb00-4c9c64c49c67

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Kyprianou.Ch06
theorem solution
    {Z Ω : Type} [MeasurableSpace Z] [MeasurableSpace Ω]
    (Q : Measure Z) [IsProbabilityMeasure Q] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : Nat) (Y : Ω → (Fin k → ℝ)) (hY : Measurable Y)
    (f : Nat → Z → (Fin k → ℝ)) (f₀ : Z → (Fin k → ℝ))
    (hf : ∀ n, Measurable (f n)) (hf₀ : Measurable f₀)
    (hconv : ∀ᵐ z ∂Q, Tendsto (fun n => f n z) atTop (nhds (f₀ z)))
    (T : Nat → Set Z) (T₀ W : Set Z)
    (hT : ∀ n, MeasurableSet (T n)) (hT₀ : MeasurableSet T₀) (hW : MeasurableSet W)
    (hstable : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ T n ↔ z ∈ T₀)
    (c : ENNReal) (hc : c ≠ ⊤)
    (hdet : ∀ (n : Nat) (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
      Q {z | z ∈ T n ∧ (∀ i, f n z i ∈ A i) ∧ z ∈ W} =
        Q (T n) * P {w | ∀ i, Y w i ∈ A i} * c) :
    ∀ (A : Fin k → Set ℝ), (∀ i, MeasurableSet (A i)) →
      Q {z | z ∈ T₀ ∧ (∀ i, f₀ z i ∈ A i) ∧ z ∈ W} =
        Q T₀ * P {w | ∀ i, Y w i ∈ A i} * c := by
  have markedClockStableRestrictedMap
      {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
      [TopologicalSpace Y] [HasOuterApproxClosed Y] [BorelSpace Y]
      (Q : Measure Z) [IsFiniteMeasure Q]
      (ν : Measure Y) [IsFiniteMeasure ν]
      (S : Nat → Set Z) (S₀ : Set Z)
      (hS : ∀ n, MeasurableSet (S n)) (hS₀ : MeasurableSet S₀)
      (f : Nat → Z → Y) (f₀ : Z → Y)
      (hf : ∀ n, Measurable (f n)) (hf₀ : Measurable f₀)
      (hstable : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ S n ↔ z ∈ S₀)
      (hconv : ∀ᵐ z ∂Q, Tendsto (fun n => f n z) atTop (nhds (f₀ z)))
      (a : Nat → ENNReal) (a₀ : ENNReal) (ha₀ : a₀ ≠ ⊤)
      (ha : Tendsto a atTop (nhds a₀))
      (hmap : ∀ n, (Q.restrict (S n)).map (f n) = a n • ν) :
      (Q.restrict S₀).map f₀ = a₀ • ν := by
    classical
    let μ₁ : FiniteMeasure Y := ⟨(Q.restrict S₀).map f₀, inferInstance⟩
    have hνscaled : IsFiniteMeasure (a₀ • ν) := by
      refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ha₀ (measure_ne_top ν _))
    let μ₂ : FiniteMeasure Y := ⟨a₀ • ν, hνscaled⟩
    have he : μ₁ = μ₂ := by
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro g
      let H : Nat → Z → ℝ := fun n => (S n).indicator (fun z => g (f n z))
      let H₀ : Z → ℝ := S₀.indicator (fun z => g (f₀ z))
      have hg : Measurable g := g.continuous.measurable
      have hHm : ∀ n, AEStronglyMeasurable (H n) Q :=
        fun n => ((hg.comp (hf n)).indicator (hS n)).aestronglyMeasurable
      have hHb : ∀ n, ∀ᵐ z ∂Q, ‖H n z‖ ≤ ‖g‖ := by
        intro n
        filter_upwards with z
        by_cases hz : z ∈ S n
        · simpa [H, hz] using g.norm_coe_le_norm (f n z)
        · simp [H, hz]
      have hHl : ∀ᵐ z ∂Q, Tendsto (fun n => H n z) atTop (nhds (H₀ z)) := by
        filter_upwards [hstable, hconv] with z hs hc
        by_cases hz : z ∈ S₀
        · have hh : Tendsto (fun n => g (f n z)) atTop (nhds (H₀ z)) := by
            simpa [H₀, hz, Function.comp_def] using (g.continuous.continuousAt.tendsto.comp hc)
          apply Tendsto.congr' _ hh
          filter_upwards [hs] with n hn
          simp [H, hn.mpr hz]
        · have hh : Tendsto (fun _ : Nat => (0 : ℝ)) atTop (nhds (H₀ z)) := by
            simpa [H₀, hz] using
              (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : ℝ)) atTop (nhds 0))
          apply Tendsto.congr' _ hh
          filter_upwards [hs] with n hn
          simp [H, show z ∉ S n from fun hn' => hz (hn.mp hn')]
      have hd := tendsto_integral_of_dominated_convergence (fun _ : Z => ‖g‖) hHm
        (integrable_const _) hHb hHl
      have hEq (n : Nat) : (∫ z, H n z ∂Q) = (a n).toReal * ∫ y, g y ∂ν := by
        rw [show H n = (S n).indicator (fun z => g (f n z)) from rfl, integral_indicator (hS n),
          ← integral_map (hf n).aemeasurable hg.aestronglyMeasurable, hmap n, integral_smul_measure]
        rfl
      have hR : Tendsto (fun n => (a n).toReal * ∫ y, g y ∂ν) atTop
          (nhds (a₀.toReal * ∫ y, g y ∂ν)) :=
        (ENNReal.tendsto_toReal ha₀ |>.comp ha).mul_const _
      have hL : (∫ z, H₀ z ∂Q) = a₀.toReal * ∫ y, g y ∂ν :=
        tendsto_nhds_unique hd (hR.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm))
      change (∫ y, g y ∂(Q.restrict S₀).map f₀) = ∫ y, g y ∂a₀ • ν
      rw [integral_map hf₀.aemeasurable hg.aestronglyMeasurable, integral_smul_measure]
      rw [show H₀ = S₀.indicator (fun z => g (f₀ z)) from rfl, integral_indicator hS₀] at hL
      exact hL
    exact congrArg FiniteMeasure.toMeasure he
  have markedClockStableSetMeasure
      {Z : Type} [MeasurableSpace Z] (Q : Measure Z) [IsFiniteMeasure Q]
      (S : Nat → Set Z) (S₀ : Set Z)
      (hS : ∀ n, MeasurableSet (S n)) (hS₀ : MeasurableSet S₀)
      (hstable : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ S n ↔ z ∈ S₀) :
      Tendsto (fun n => Q (S n)) atTop (nhds (Q S₀)) := by
    classical
    let f : Nat → Z → ENNReal := fun n => (S n).indicator (fun _ => 1)
    let f₀ : Z → ENNReal := S₀.indicator (fun _ => 1)
    have hm : ∀ n, Measurable (f n) := fun n => measurable_const.indicator (hS n)
    have hb : ∀ n, f n ≤ᵐ[Q] (fun _ => 1) := by
      intro n
      filter_upwards with z
      by_cases hz : z ∈ S n <;> simp [f, hz]
    have hf : ∀ᵐ z ∂Q, Tendsto (fun n => f n z) atTop (nhds (f₀ z)) := by
      filter_upwards [hstable] with z hz
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [hz] with n hn
      by_cases hz₀ : z ∈ S₀
      · simp [f, f₀, hz₀, hn.mpr hz₀]
      · simp [f, f₀, hz₀, show z ∉ S n from fun h => hz₀ (hn.mp h)]
    have hd := tendsto_lintegral_of_dominated_convergence (fun _ : Z => (1 : ENNReal))
      hm hb (by simp [measure_ne_top]) hf
    have hfn (n : Nat) : (∫⁻ z, f n z ∂Q) = Q (S n) := lintegral_indicator_one (hS n)
    have hf₀ : (∫⁻ z, f₀ z ∂Q) = Q S₀ := lintegral_indicator_one hS₀
    simpa only [hfn, hf₀] using hd
  have markedClockExtFiniteRectangles
      {ι : Type} [Finite ι] {V : ι → Type} [∀ i, MeasurableSpace (V i)]
      (μ ν : Measure (∀ i, V i)) [IsFiniteMeasure μ]
      (h : ∀ A : ∀ i, Set (V i), (∀ i, MeasurableSet (A i)) →
        μ {v | ∀ i, v i ∈ A i} = ν {v | ∀ i, v i ∈ A i}) :
      μ = ν := by
    let C : Set (Set (∀ i, V i)) :=
      Set.pi Set.univ '' Set.pi Set.univ (fun i => {s : Set (V i) | MeasurableSet s})
    have hu : (Set.univ : Set (∀ i, V i)) ∈ C := by
      refine ⟨fun _ => Set.univ, ?_, ?_⟩
      · intro i _
        exact MeasurableSet.univ
      · ext v
        change (∀ i ∈ Set.univ, v i ∈ (Set.univ : Set (V i))) ↔ _
        simp
    have hcover : (⋃ _ : Nat, (Set.univ : Set (∀ i, V i))) = Set.univ := by
      ext v
      constructor
      · intro _
        exact Set.mem_univ v
      · intro _
        exact Set.mem_iUnion.mpr ⟨0, Set.mem_univ v⟩
    apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) generateFrom_pi.symm
      isPiSystem_pi hcover (fun _ => hu) (fun _ => measure_ne_top μ _)
    intro E hE
    rcases hE with ⟨A, hA, rfl⟩
    have he : Set.pi Set.univ A = {v | ∀ i, v i ∈ A i} := by
      ext v
      exact Set.mem_pi.trans (by simp)
    rw [he]
    exact h A fun i => hA i (Set.mem_univ i)
  have hmrect (A : Fin k → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
      MeasurableSet {v : Fin k → ℝ | ∀ i, v i ∈ A i} := by
    have heq : {v : Fin k → ℝ | ∀ i, v i ∈ A i} =
        ⋂ i, (fun v : Fin k → ℝ => v i) ⁻¹' A i := by
      ext v
      simp
    rw [heq]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (hA i)
  have hpre (S : Set Z) (g : Z → (Fin k → ℝ)) (A : Fin k → Set ℝ) :
      g ⁻¹' {v | ∀ i, v i ∈ A i} ∩ (S ∩ W) =
        {z | z ∈ S ∧ (∀ i, g z i ∈ A i) ∧ z ∈ W} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have hmap (n : Nat) : (Q.restrict (T n ∩ W)).map (f n) = (Q (T n) * c) • P.map Y := by
    apply markedClockExtFiniteRectangles
    intro A hA
    rw [Measure.map_apply (hf n) (hmrect A hA),
      Measure.restrict_apply ((hf n) (hmrect A hA)), hpre,
      hdet n A hA, Measure.smul_apply, smul_eq_mul, Measure.map_apply hY (hmrect A hA)]
    change Q (T n) * P {w | ∀ i, Y w i ∈ A i} * c =
      Q (T n) * c * P {w | ∀ i, Y w i ∈ A i}
    ac_rfl
  have hs : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ T n ∩ W ↔ z ∈ T₀ ∩ W := by
    filter_upwards [hstable] with z hz
    filter_upwards [hz] with n hn
    simp only [Set.mem_inter_iff, hn]
  have ha : Tendsto (fun n => Q (T n) * c) atTop (nhds (Q T₀ * c)) :=
    by
      simpa only [mul_comm c] using
        ENNReal.Tendsto.const_mul (markedClockStableSetMeasure Q T T₀ hT hT₀ hstable) (Or.inr hc)
  have he : (Q.restrict (T₀ ∩ W)).map f₀ = (Q T₀ * c) • P.map Y :=
    markedClockStableRestrictedMap Q (P.map Y) (fun n => T n ∩ W) (T₀ ∩ W)
      (fun n => (hT n).inter hW) (hT₀.inter hW) f f₀ hf hf₀ hs hconv
      (fun n => Q (T n) * c) (Q T₀ * c) (ENNReal.mul_ne_top (measure_ne_top Q _) hc) ha hmap
  intro A hA
  have he' := congrArg (fun M : Measure (Fin k → ℝ) => M {v | ∀ i, v i ∈ A i}) he
  rw [Measure.map_apply hf₀ (hmrect A hA), Measure.restrict_apply (hf₀ (hmrect A hA)),
    hpre, Measure.smul_apply, smul_eq_mul, Measure.map_apply hY (hmrect A hA)] at he'
  change Q {z | z ∈ T₀ ∧ (∀ i, f₀ z i ∈ A i) ∧ z ∈ W} =
    Q T₀ * c * P {w | ∀ i, Y w i ∈ A i} at he'
  rw [he']
  ac_rfl
