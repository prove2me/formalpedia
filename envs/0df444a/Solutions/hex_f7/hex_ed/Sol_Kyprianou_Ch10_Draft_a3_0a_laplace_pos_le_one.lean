-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_0a_laplace_pos_le_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:32:09.194618+00:00
-- url     : https://prove2.me/submissions/271d1f10-dd98-4a09-a499-bf037542a671

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_af.hex_d2.Thm_Kyprianou_Ch10_Grey_population_positive_laplace_all_times
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

/-- A3-0a: Laplace bounds. Positivity cites the Proved donor
`population_positive_laplace_all_times`; `≤ 1` is the pointwise bound
`expNegMass θ m ≤ 1` integrated over a probability measure; the `θ = 0`
value is WillR's indicator identity
`laplace Y x t 0 = law x {process t ≠ ⊤}` plus `ConservativePopulation`. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) :
    (∀ (x t θ : Time), 0 < laplace Y x t θ ∧ laplace Y x t θ ≤ 1) ∧
    (∀ (x t : Time), laplace Y x t 0 = 1) := by
  have hb : ∀ (θ : Time) (m : Mass), expNegMass θ m ≤ 1 := by
    intro θ m
    unfold expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
  refine ⟨fun x t θ => ⟨?_, ?_⟩, fun x t => ?_⟩
  · exact population_positive_laplace_all_times Y hB hM hCd t x θ
  · letI := Y.probability x
    unfold laplace
    calc ∫⁻ ω, expNegMass θ (Y.process t ω) ∂Y.law x
        ≤ ∫⁻ _, (1 : Mass) ∂Y.law x :=
          lintegral_mono_ae (ae_of_all _ fun ω => hb θ _)
      _ = 1 := by simp
  · have hlap : laplace Y x t 0 = Y.law x {w | Y.process t w ≠ ⊤} := by
      unfold laplace
      have hF : (fun w => expNegMass 0 (Y.process t w)) =
          {w | Y.process t w ≠ ⊤}.indicator (1 : Ω → Mass) := by
        funext w
        by_cases hw : Y.process t w = ⊤ <;> simp [expNegMass, hw]
      have hSet : MeasurableSet {w | Y.process t w ≠ ⊤} :=
        (Y.measurable_coordinate t (measurableSet_singleton ⊤)).compl
      rw [hF, lintegral_indicator_one hSet]
    rw [hlap, hC x t]
