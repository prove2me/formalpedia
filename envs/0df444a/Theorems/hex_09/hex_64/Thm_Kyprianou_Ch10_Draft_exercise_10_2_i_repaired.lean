-- Prove2me | Theorems.hex_09.hex_64.Thm_Kyprianou_Ch10_Draft_exercise_10_2_i_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_i_repaired
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T20:53:52.596845+00:00
-- url     : https://prove2.me/theorems/09644532-4130-5d1e-b7cd-5077f5b27a63
-- title:
--   Exercise 10.2(i) REPAIRED twin: non-degenerate mechanism
-- statement:
--   Repaired twin of Exercise 10.2(i) (Kyprianou 2006, Ch.10). Identical to Kyprianou.Ch10.Draft.exercise_10_2_i except for one added hypothesis, inserted after the slope hypothesis: there exists $\theta > 0$ with $\psi(\theta) > 0$, where $\psi$ is the branching mechanism. As published, part (i) is false: with the zero mechanism $\psi \u2261 0$ the right inverse $\Phi(q)$ is $\top$ for every $q > 0$, so the prefactor $\Phi(q)/(qx)$ is $0$ while the $q$-resolvent of the conditioned process is $1$ at $x = q = 1$ (accepted disproof of the original). The added hypothesis kills exactly that refutation class, since $\psi \u2261 0$ admits no such $\theta$; and for a L\u00e9vy--Khintchine mechanism with $\psi'(0+) \u2265 0$ it implies $\psi(\theta) > 0$ for all $\theta > 0$ and $\Phi(q)$ finite for all $q > 0$, which is what the resolvent identity consumes. In the genuine Feller model $\psi(\theta) = \theta^2/2$ at $x = q = 1$ with a tent test function, both sides equal $0.426798527014$ (verified numerically to 40 digits). The published part (i) and the parent exercise_10_2 are untouched; this is a preparatory, ruling-preserving twin.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(i); repaired twin prepared 2026-12-07 (non-degeneracy hypothesis only). Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_2_i_repaired :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
  Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
  T.killing = 0 →
  (∃ slope : EReal,
    HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
  (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →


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
