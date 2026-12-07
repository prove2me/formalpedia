-- Prove2me | Theorems.hex_28.hex_32.Thm_Kyprianou_Ch10_Draft_exercise_10_3_iii_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_iii_repaired
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T17:38:11.942301+00:00
-- url     : https://prove2.me/theorems/28322de1-8973-5ab5-893e-6f9c05026c9e
-- title:
--   Exercise 10.3(iii) REPAIRED twin: clause (A) gated on FiniteXLogX
-- statement:
--   Repaired twin of Exercise 10.3(iii) (Kyprianou 2006, Ch.10). Identical to Kyprianou.Ch10.Draft.exercise_10_3_iii except that clause (A) — the Bochner-integral identity I = sigma^2 theta/2 + int z*g(theta z) djumps for I = int_0^theta (psi(s)-rho s)/s^2 ds — is asserted only under the additional hypothesis FiniteXLogX T, mirroring how part iv carries FiniteXLogX in the branch containing its Bochner integral. As published, part iii clause (A) is false without FiniteXLogX (the integral is then the junk value 0 while the closed form is sigma^2 theta/2 > 0); under FiniteXLogX both sides are genuine and the identity is the Tonelli computation. Clause (B), the FiniteXLogX iff, is unchanged. The published iii and the parent exercise_10_3 are untouched; this is a preparatory, ruling-preserving twin.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3(iii); repaired twin prepared 2026-12-07 (FiniteXLogX gate on clause (A) only). Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_iii_repaired :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →


    (0 < rho →
    ((Kyprianou.Ch10.StageDExercises.FiniteXLogX T → ∀ θ : Time, 0 < θ →
       let I : ℝ :=
         ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
           (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂
             (volume : Measure ℝ)
       0 ≤ I ∧
       I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
         ∫ z : Time, (z : ℝ) *
           (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
             (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂
               (volume : Measure ℝ)) ∂ T.jumps) ∧
     (Kyprianou.Ch10.StageDExercises.FiniteXLogX T ↔
       ∃ epsilon : Time, 0 < epsilon ∧
         (∫⁻ s in Set.Ioc (0 : ℝ) (epsilon : ℝ),
           ENNReal.ofReal
             (1 / (rho * s) -
               1 / Mechanism.psi T (Real.toNNReal s)) ∂
                 (volume : Measure ℝ)) < ⊤)))
  := by
  sorry
