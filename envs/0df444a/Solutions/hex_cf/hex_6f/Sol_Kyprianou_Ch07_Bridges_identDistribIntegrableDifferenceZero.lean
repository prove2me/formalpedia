-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.identDistribIntegrableDifferenceZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:34:16.397378+00:00
-- url     : https://prove2.me/submissions/94e4cc8e-3bd1-47f1-b354-a48949546547

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Z : Omega → Real) (hLaw : IdentDistrib Y Z P P)
    (hY : 0 ≤ᵐ[P] Y) (hZ : 0 ≤ᵐ[P] Z)
    (hI : Integrable (fun w => Y w-Z w) P) :
    (∫ w, Y w-Z w ∂P)=0 := by
  let F (n : Nat) (w : Omega) := min (Y w) (n:Real)-min (Z w) (n:Real)
  have hMeas (n : Nat) : AEStronglyMeasurable (F n) P :=
    ((hLaw.aemeasurable_fst.min aemeasurable_const).sub
      (hLaw.aemeasurable_snd.min aemeasurable_const)).aestronglyMeasurable
  have hBound (n : Nat) : ∀ᵐ w ∂P, ‖F n w‖≤‖Y w-Z w‖ := by
    exact Eventually.of_forall fun w => by
      simp only [F,Real.norm_eq_abs]
      simpa using abs_min_sub_min_le_max (Y w) (n:Real) (Z w) (n:Real)
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n : Nat => F n w) atTop (nhds (Y w-Z w)) := by
    exact Eventually.of_forall fun w => by
      obtain ⟨N,hN⟩ := exists_nat_ge (max (Y w) (Z w))
      have hEq : (fun n : Nat => F n w) =ᶠ[atTop] (fun _ : Nat => Y w-Z w) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have he : (N:Real)≤(n:Real) := by exact_mod_cast hn
        simp [F,min_eq_left ((le_max_left _ _).trans (hN.trans he)),
          min_eq_left ((le_max_right _ _).trans (hN.trans he))]
      exact tendsto_const_nhds.congr' hEq.symm
  have hInt (n : Nat) : (∫ w, F n w ∂P)=0 := by
    have hYint : Integrable (fun w => min (Y w) (n:Real)) P := by
      apply (integrable_const (n:Real)).mono' (hLaw.aemeasurable_fst.min aemeasurable_const).aestronglyMeasurable
      filter_upwards [hY] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hw (Nat.cast_nonneg _))]
      exact min_le_right _ _
    have hZint : Integrable (fun w => min (Z w) (n:Real)) P := by
      apply (integrable_const (n:Real)).mono' (hLaw.aemeasurable_snd.min aemeasurable_const).aestronglyMeasurable
      filter_upwards [hZ] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hw (Nat.cast_nonneg _))]
      exact min_le_right _ _
    have he : (∫ w, min (Y w) (n:Real) ∂P) =
        ∫ w, min (Z w) (n:Real) ∂P :=
      (hLaw.comp (measurable_id.min measurable_const)).integral_eq
    dsimp [F]
    rw [integral_sub hYint hZint,he,sub_self]
  have hConv := tendsto_integral_of_dominated_convergence
    (fun w => ‖Y w-Z w‖) hMeas hI.norm hBound hLim
  simp_rw [hInt] at hConv
  exact tendsto_nhds_unique hConv tendsto_const_nhds
