-- Prove2me | solution 1 for Noba2021.Bridges.stoppedObservableFutureJoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:26:02.568532+00:00
-- url     : https://prove2.me/submissions/1c51601b-fa9c-45e2-96c0-e1d393612c09

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω A : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → A) (hU : Measurable[hτ.measurableSpace] U) :
    let S := {ω | τ ω ≠ ⊤}
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    let m := P.restrict S
    AEMeasurable V P ∧
    Measure.map (fun ω => (U ω,V ω)) m =
      (Measure.map U m).prod (Measure.map (fun ω t => M.X t ω) P) := by
  dsimp only
  let S := {ω | τ ω ≠ ⊤}
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  let m := P.restrict S
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  have hs : Measurable s := ENNReal.measurable_toNNReal.comp hτ.measurable'
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hUm : Measurable U := hU.mono hτ.measurableSpace_le le_rfl
  obtain ⟨Z,hZm,hZX,_⟩ := Kyprianou.Ch04.ito43_levy_joint_version P M.X M.levy
  let W (ω : Ω) (t : ℝ≥0) := Z (s ω+t) ω-Z (s ω) ω
  have hmW : Measurable W := by
    refine measurable_pi_lambda _ (fun t => ?_)
    exact (hZm.comp ((hs.add measurable_const).prodMk measurable_id)).sub
      (hZm.comp (hs.prodMk measurable_id))
  have hV : AEMeasurable V P := hmW.aemeasurable.congr
    (hZX.mono (fun ω hw => funext (fun t => by simp only [W,V,hw])))
  refine ⟨hV,?_⟩
  let μ := m.map U
  let ν := P.map X
  let J (ω : Ω) := (U ω,V ω)
  have hJ : AEMeasurable J m := hUm.aemeasurable.prodMk hV.restrict
  letI : IsFiniteMeasure μ := m.isFiniteMeasure_map U
  letI : IsFiniteMeasure ν := P.isFiniteMeasure_map X
  change m.map J = μ.prod ν
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let A' := U ⁻¹' A
  let I := A'.indicator (fun _ : Ω => (1:ℝ))
  have hA' : MeasurableSet[hτ.measurableSpace] A' := hU hA
  have hAm : MeasurableSet A' := hτ.measurableSpace_le A' hA'
  have hI : Measurable I := measurable_const.indicator hAm
  have hIe : I ⁻¹' ({1}:Set ℝ) = A' := by
    ext ω
    by_cases h : ω ∈ A' <;> simp [I,h]
  have hRep (ω : Ω) (hw : τ ω ≠ ⊤) : τ ω = (s ω : WithTop ℝ≥0) := by
    dsimp [s]
    cases h : τ ω with
    | top => exact (hw h).elim
    | coe r => rfl
  have HM := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ s (fun ω hw => hRep ω (bne_iff_ne.mp hw)) A' (fun t => (hA'.2 t))
  have hS : {ω | (τ ω != ⊤) = true} = S := by
    ext ω
    exact bne_iff_ne
  rw [hS] at HM
  change m.map (fun ω => (I ω,V ω)) = (m.map I).prod ν at HM
  have he := congrArg (fun m' : Measure (ℝ × (ℝ≥0 → ℝ)) => m' (({1}:Set ℝ) ×ˢ B)) HM
  rw [Measure.map_apply_of_aemeasurable (hI.aemeasurable.prodMk hV.restrict)
    ((measurableSet_singleton _).prod hB),Measure.prod_prod,
    Measure.map_apply hI (measurableSet_singleton _),hIe] at he
  rw [Measure.map_apply_of_aemeasurable hJ (hA.prod hB)]
  rw [show J ⁻¹' (A ×ˢ B) = (I ⁻¹' ({1}:Set ℝ)) ∩ (V ⁻¹' B) by
    rw [hIe]; rfl]
  rw [← show (fun ω => (I ω,V ω)) ⁻¹' (({1}:Set ℝ) ×ˢ B) =
    (I ⁻¹' ({1}:Set ℝ)) ∩ (V ⁻¹' B) from rfl,he]
  rw [show μ A = m A' from Measure.map_apply hUm hA]
