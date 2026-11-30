-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.negativeStepMarginPositiveProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:53:01.245369+00:00
-- url     : https://prove2.me/submissions/f2e33aa8-a751-4307-aff1-93d2f6720379

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Omega → Real) (h : 0 < P {w | Z w<0}) :
    ∃ d : Real, 0<d ∧ 0<P {w | Z w≤ -d} := by
  let E (n : Nat) : Set Omega := {w | Z w≤ -(1/(n+1:Real))}
  have hEq : {w | Z w<0} = ⋃ n : Nat, E n := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := exists_nat_gt (1/(-Z w))
      have hh : 1 < (n:Real)*(-Z w) := (div_lt_iff₀ (by linarith)).1 hn
      refine ⟨n,?_⟩
      change Z w ≤ -(1/(n+1:Real))
      have h1 : 1 ≤ (-Z w)*(n+1:Real) := by nlinarith
      linarith [(div_le_iff₀ (show 0<(n+1:Real) by positivity)).2 h1]
    · rintro ⟨n,hn⟩
      change Z w≤ -(1/(n+1:Real)) at hn
      have hp : 0<1/(n+1:Real) := by positivity
      linarith
  by_contra! H
  have hz (n : Nat) : P (E n)=0 := by
    exact le_antisymm (H (1/(n+1:Real)) (by positivity)) bot_le
  rw [hEq] at h
  have hle := measure_iUnion_le (μ:=P) E
  simp_rw [hz,tsum_zero] at hle
  exact h.not_ge hle
