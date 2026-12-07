-- Prove2me | Theorems.hex_21.hex_02.Thm_Kyprianou_Ch10_Draft_exercise_10_2_i_resolvent_core
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T21:11:44.29901+00:00
-- url     : https://prove2.me/theorems/2102aab1-9ba1-54cd-aa49-b5fcc5fe05cd
-- title:
--   Exercise 10.2(i) resolvent identity under pointwise psi > 0
-- statement:
--   The $q$-resolvent identity of Exercise 10.2(i) (Kyprianou 2006, Ch.10) under the pointwise hypothesis $\psi(\theta) > 0$ for all $\theta > 0$, in place of the repaired twin's existential non-degeneracy hypothesis. This is the fluctuation-theory core of the repaired part (i): the Wiener--Hopf form of the resolvent of the conditioned (h-transformed) spectrally positive L\u00e9vy process, with the running supremum law on the right. It is the child that carries the genuine stochastic-analysis content, separated from the analytic trichotomy lemma that derives pointwise positivity from one positive value.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(i); fluctuation-theory core of the repaired twin. Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal,
    HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) →


    (∀ (x q : Time), 0 < x → 0 < q →    ∀ (C : Conditioning.CandidateLaw Ω) (kill : Ω → Mass)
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
              (volume : Measure ℝ)))
  := by
  sorry
