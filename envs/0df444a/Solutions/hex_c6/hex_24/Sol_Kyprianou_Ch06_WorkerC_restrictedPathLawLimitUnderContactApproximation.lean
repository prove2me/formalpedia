-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.restrictedPathLawLimitUnderContactApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:27:41.459818+00:00
-- url     : https://prove2.me/submissions/e487f710-8ebb-45e0-adc0-3c73f1f349d6

import Theorems.hex_44.hex_8c.Thm_Kyprianou_Ch06_WorkerC_restrictedLawLimitUnderContactApproximation
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

/-- Varying-event factorisations of full coordinate path laws survive
almost sure coordinatewise convergence on the limiting event. -/
theorem solution {Omega I E : Type} [MeasurableSpace Omega]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Nat → Omega → I → E) (V Z : Omega → I → E)
    (hY : ∀ n i, Measurable (fun w => Y n w i))
    (hV : ∀ i, Measurable (fun w => V w i)) (hZ : ∀ i, Measurable (fun w => Z w i))
    (D : Nat → Set Omega) (A : Set Omega)
    (hD : ∀ n, MeasurableSet (D n)) (hA : MeasurableSet A)
    (hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A)
    (hLimit : ∀ᵐ w ∂P, w ∈ A → ∀ i, Tendsto (fun n => Y n w i) atTop (nhds (V w i)))
    (hLaw : ∀ n, (P.restrict (D n)).map (Y n) = P (D n) • P.map Z) :
    (P.restrict A).map V = P A • P.map Z := by
  classical
  let mu := (P.restrict A).map V
  let nu := P A • P.map Z
  have hYm (n : Nat) : Measurable (Y n) := measurable_pi_lambda _ (hY n)
  have hVm : Measurable V := measurable_pi_lambda _ hV
  have hZm : Measurable Z := measurable_pi_lambda _ hZ
  have hJ (J : Finset I) : mu.map J.restrict = nu.map J.restrict := by
    let Y' (n : Nat) (w : Omega) : J → E := fun i => Y n w i.val
    let V' (w : Omega) : J → E := fun i => V w i.val
    let Z' (w : Omega) : J → E := fun i => Z w i.val
    have hY' (n : Nat) : Measurable (Y' n) := measurable_pi_lambda _ (fun i => hY n i.val)
    have hV' : Measurable V' := measurable_pi_lambda _ (fun i => hV i.val)
    have hZ' : Measurable Z' := measurable_pi_lambda _ (fun i => hZ i.val)
    have hLaw' (n : Nat) : (P.restrict (D n)).map (Y' n) = P (D n) • P.map Z' := by
      have hm := congrArg (fun m : Measure (I → E) => m.map J.restrict) (hLaw n)
      rw [Measure.map_map (Finset.measurable_restrict J) (hYm n),Measure.map_smul,
        Measure.map_map (Finset.measurable_restrict J) hZm] at hm
      exact hm
    have hLimit' : ∀ᵐ w ∂P, w ∈ A → Tendsto (fun n => Y' n w) atTop (nhds (V' w)) := by
      filter_upwards [hLimit] with w hw
      intro ha
      rw [tendsto_pi_nhds]
      exact fun i => hw ha i.val
    have h := Kyprianou.Ch06.WorkerC.restrictedLawLimitUnderContactApproximation P
      Y' V' Z' hY' hV' hZ' D A hD hA hEvents hLimit' hLaw'
    dsimp [mu,nu]
    rw [Measure.map_map (Finset.measurable_restrict J) hVm,Measure.map_smul,
      Measure.map_map (Finset.measurable_restrict J) hZm]
    exact h
  have hfin : mu univ ≠ ⊤ := measure_ne_top _ _
  haveI : IsFiniteMeasure mu := ⟨lt_top_iff_ne_top.mpr hfin⟩
  have hu : mu univ = nu univ := by
    dsimp [mu,nu]
    rw [Measure.map_apply hVm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
      Measure.map_apply hZm MeasurableSet.univ,
      preimage_univ,measure_univ,mul_one]
  apply ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet)
      (fun i => (MeasurableSet.univ : MeasurableSet (Set.univ : Set E)))) ?_ hu
  rintro S ⟨J,B,hB,rfl⟩
  let C : Set (J → E) := Set.pi univ (fun i => B i.val)
  have hC : MeasurableSet C := MeasurableSet.pi Set.countable_univ (fun i _ => hB i.val (mem_univ _))
  have h := congrArg (fun m : Measure (J → E) => m C) (hJ J)
  rw [Measure.map_apply (Finset.measurable_restrict J) hC,
    Measure.map_apply (Finset.measurable_restrict J) hC] at h
  have he : J.restrict ⁻¹' C = Set.pi (J : Set I) B := by
    ext z
    simp only [mem_preimage, C,Set.mem_pi,mem_univ,true_and,forall_true_left]
    exact ⟨fun hz i hi => hz ⟨i,hi⟩,fun hz i => hz i.val i.property⟩
  rw [he] at h
  exact h
