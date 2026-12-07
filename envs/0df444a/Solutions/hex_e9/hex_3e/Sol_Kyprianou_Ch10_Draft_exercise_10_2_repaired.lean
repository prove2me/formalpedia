-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_repaired
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:23:04.095081+00:00
-- url     : https://prove2.me/submissions/8b4d295e-62c1-4029-8f94-479593d5ffb7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas
import Theorems.hex_09.hex_64.Thm_Kyprianou_Ch10_Draft_exercise_10_2_i_repaired
import Theorems.hex_33.hex_d3.Thm_Kyprianou_Ch10_Draft_exercise_10_2_ii_repaired
import Theorems.hex_c7.hex_2b.Thm_Kyprianou_Ch10_Draft_exercise_10_2_iii_repaired

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        Levy.HasLevyLaw X →
        HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal,
          HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
        (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
        (∀ (x q : Time), 0 < x → 0 < q →
          ∀ (C : Conditioning.CandidateLaw Ω) (kill : Ω → Mass)
            (f : Time → Time),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Killing.HasExponentialKilling (X.law (x : ℝ)) kill q →
            IndependentKilling X kill →
            Continuous f → HasCompactSupport f →
              (∫⁻ t in Set.Ici (0 : ℝ),
                ENNReal.ofReal (Real.exp (-((q : ℝ) * t))) *
                (∫⁻ ω, (f (Real.toNNReal (X.path (Real.toNNReal t) ω)) : Mass) ∂ C.tilted) ∂
                  (volume : Measure ℝ)) =
              ENNReal.ofReal
                ((Progeny.rightInverse (Mechanism.psi T) q).toReal /
                  ((q : ℝ) * (x : ℝ))) *
              (∫⁻ y in Set.Ioc (0 : ℝ) (x : ℝ),
                ENNReal.ofReal
                  (Real.exp (-((Progeny.rightInverse (Mechanism.psi T) q).toReal * y))) *
                (∫⁻ z : Mass,
                  (f (Real.toNNReal ((x : ℝ) + z.toReal - y)) : Mass) *
                  ENNReal.ofReal ((x : ℝ) + z.toReal - y) ∂
                  (X.law (x : ℝ)).map (Kyprianou.Ch10.StageDExercises.runningSup X x kill)) ∂
                    (volume : Measure ℝ))) ∧
        (∀ x : Time, 0 < x →
          ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
            ∀ B : Set ℝ, MeasurableSet B →
              (∫⁻ t in Set.Ici (0 : ℝ),
                C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
                  (volume : Measure ℝ)) =
              (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
                ENNReal.ofReal ((y / (x : ℝ)) *
                  (W (Real.toNNReal y) -
                    (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
                  (volume : Measure ℝ))) ∧
        (CriticalMechanism (Mechanism.psi T) →
          ∀ (x : Time), 0 < x →
            ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
              Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
              Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
              Continuous W →
              (∀ (y z : ℝ), 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
                C.tilted {ω | Kyprianou.Ch10.StageDExercises.firstAbove X z ω <
                  Kyprianou.Ch10.StageDExercises.firstBelow X y ω} =
                  ENNReal.ofReal (1 -
                    (y / (x : ℝ)) *
                      (W (Real.toNNReal ((z : ℝ) - (x : ℝ))) /
                        W (Real.toNNReal (z - y))))) ∧
              C.tilted {ω | Tendsto (fun t : Time => X.path t ω) atTop atTop} = 1)
    := by
  intro Ω m X T hLaw hExp hkill hslope hnondeg
  exact ⟨Kyprianou.Ch10.Draft.exercise_10_2_i_repaired Ω m X T hLaw hExp hkill hslope hnondeg,
         Kyprianou.Ch10.Draft.exercise_10_2_ii_repaired Ω m X T hLaw hExp hkill hslope hnondeg,
         Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired Ω m X T hLaw hExp hkill hslope hnondeg⟩
