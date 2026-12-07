-- Prove2me | Theorems.hex_05.hex_d8.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_markov_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_markov_repaired
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:48:17.218959+00:00
-- url     : https://prove2.me/theorems/05d8cf47-6bba-5427-8789-3da57078b2bb
-- title:
--   Tilted path Markov property for Exercise 10.3 part (ii) (repaired, Type 0)
-- statement:
--   The tilted (size-biased, survival-conditioned) path law of a critical continuous-state branching process is Markov with the size-biased transition kernel QT. Under the hypotheses of Exercise 10.3 part (ii) with rho = 0, for every pair of times s and t, every event A in the natural history up to s, and every measurable set B of masses, the tilted probability that the path is in A and the mass at time s+t lies in B equals the tilted expectation over A of QT applied to the mass at time s. In words: given the history up to s, the tilted future depends only on the present mass, through the size-biased kernel. This is the two-horizon joint law of the tilted measure; it is what the density-at-(s+t) computation together with the Markov property of the original law yields, and it is the missing Markov step in the proof that the tilted population escapes to infinity. Repair of exercise_10_3_ii_tilted_markov (0ff89725), which was published at {Ω : Type*}; every banked Ch10 donor it needs (restricted Markov law, kernel measurability, zero-initial law, scaled branching martingale, horizon-law compatibility) is stated at {Ω : Type} only, so the Type* form is not provable from platform materials. This repaired node states the identical lemma at {Ω : Type}, matching the twin exercise_10_3_iii_repaired convention and the part-(ii) certificate def, which live at Type 0.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3 part (ii); Missing Lemma 1 of the part-(ii) repair verdict (two-horizon joint law of the tilted measure).

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_2b.hex_e8.Def_Kyprianou_Ch10_TiltedTransitionKernel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_markov_repaired {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hCad : HasCadlagPaths Y)
    (hCons : ConservativePopulation Y) (hT : HasIdentifiedMechanism Y T)
    (hSlope : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hrho : 0 ≤ rho)
    (hk : T.killing = 0)
    (hDeriv : Tendsto
      (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
      atTop atTop)
    (hTail : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤)
    (hρ0 : rho = 0) (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω)
    (hCnd : Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C) :
    ∀ (s t : Time) (A : Set Ω), MeasurableSet[naturalPast Y s] A →
      ∀ B : Set Mass, MeasurableSet B →
        C.tilted (A ∩ {ω | Y.process (s + t) ω ∈ B}) =
          ∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂ C.tilted := by sorry
