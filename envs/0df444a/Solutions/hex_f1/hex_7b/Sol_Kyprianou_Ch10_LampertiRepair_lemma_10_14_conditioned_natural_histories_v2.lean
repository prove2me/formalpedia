-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.lemma_10_14_conditioned_natural_histories_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:22:25.177903+00:00
-- url     : https://prove2.me/submissions/edc9a653-8382-42de-b3d9-e01228ca1339
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d0.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_actual_conditioned_lamperti_complete
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast populationDensity)
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution :
    ∀ (ΩX ΩY : Type) (mX : MeasurableSpace ΩX) (mY : MeasurableSpace ΩY),
      letI : MeasurableSpace ΩX := mX
      letI : MeasurableSpace ΩY := mY
      ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
        (T : Mechanism.Parameters) (XC : Time → Conditioning.CandidateLaw ΩX)
        (YC : Time → Conditioning.CandidateLaw ΩY),
      Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
  HasBranching Y → HasPathMarkov Y →
  HasCadlagPaths Y → HasIdentifiedMechanism Y T →
  CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
  (∀ x : Time, 0 < x →
    (XC x).original = X.law (x : ℝ) ∧
    (YC x).original = Y.law x ∧
    Conditioning.HasConditionedProbability (XC x) ∧
    Conditioning.HasConditionedProbability (YC x) ∧
    (∀ (t : Time) (A : Set ΩX), 0 < t →
      @MeasurableSet ΩX (Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t) A →
      (XC x).tilted A =
        ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
    (∀ (t : Time) (A : Set ΩY), 0 < t →
      @MeasurableSet ΩY (naturalPast Y t) A →
      (YC x).tilted A =
        ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
  (∀ x : Time, 0 < x → ∀ᵐ w ∂(YC x).tilted, ∀ t : Time,
    ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) →
  (∀ x : Time, 0 < x →
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        ENNReal.ofReal
          (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
    (YC x).tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω)) ∧
  (∀ x : Time, 0 < x →
    (YC x).tilted.map
      (fun ω : ΩY => fun t : Time =>
        encodeKilled (lampertiReverse Y ω t)) =
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path
          (Levy.firstStrictNegative X.path) t ω))) := by
  intro ΩX ΩY mX mY
  letI : MeasurableSpace ΩX := mX
  letI : MeasurableSpace ΩY := mY
  intro X Y T XC YC hX hK hB hM _ hID _ hk _ hCond hRight
  have prefix_mono {A V : Type} [MeasurableSpace V] (f : Time → A → V) :
      Monotone (fun t : Time => MeasurableSpace.comap
        (fun w : A => fun s : {s : Time // s ≤ t} => f s.1 w) inferInstance) := by
    intro r t hrt
    let res := fun g : {s : Time // s ≤ t} → V =>
      fun j : {s : Time // s ≤ r} => g ⟨j.1,j.2.trans hrt⟩
    have hr : Measurable res := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    let ev := fun w : A => fun s : {s : Time // s ≤ t} => f s.1 w
    have hm : @Measurable A ({s : Time // s ≤ t} → V)
        (MeasurableSpace.comap ev inferInstance) inferInstance ev :=
      Measurable.of_comap_le le_rfl
    exact (hr.comp hm).comap_le
  have hBoth (x : Time) (hx : 0 < x) :
      (XC x).tilted.map (fun ω : ΩX => fun t : Time => ENNReal.ofReal
        (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
        (YC x).tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω) ∧
      (YC x).tilted.map (fun ω : ΩY => fun t : Time =>
        encodeKilled (lampertiReverse Y ω t)) =
      (XC x).tilted.map (fun ω : ΩX => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t ω)) := by
    obtain ⟨hxo,hyo,hXQ,hYQ,hXD,hYD⟩ := hCond x hx
    let LX := { XC x with filtration := levyNaturalPast X, filtration_increases := prefix_mono X.path }
    let LY := { YC x with filtration := naturalPast Y, filtration_increases := prefix_mono Y.process }
    have hCX : IsLevyConditioning X x LX := ⟨hxo,fun _ => rfl,hXD⟩
    have hCY : IsPopulationConditioning Y 0 x LY := ⟨hyo,fun _ => rfl,hYD⟩
    exact Kyprianou.Ch10.LampertiRepair.actual_conditioned_lamperti_complete X Y T hX hK hk hB hM hID x hx LX LY hCX hCY hXQ hYQ (hRight x hx)
  exact ⟨fun x hx => (hBoth x hx).1,fun x hx => (hBoth x hx).2⟩

