-- Prove2me | solution 1 for Kyprianou.Ch06.observableVersionFromDiagonalRewardApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:57:55.476671+00:00
-- url     : https://prove2.me/submissions/a70b3b87-ec16-4d87-91ab-1557111b3d4e

import Theorems.hex_6b.hex_b5.Thm_Kyprianou_Ch06_observableVersionOfVanishingMeanSquareError
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal Topology
set_option autoImplicit false

/-- A diagonal choice of vanishing-variance observable approximants gives
a measurable version of the common limit of the reward rows. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : MeasurableSpace Omega) (hG : G ≤ m)
    (f Y : ℕ → ℕ → Omega → ℝ) (g : Omega → ℝ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (nhds 0))
    (C : ℝ)
    (hf : ∀ n k, @Measurable Omega ℝ G inferInstance (f n k))
    (hY : ∀ n k, @AEStronglyMeasurable Omega ℝ _ m m (Y n k) P)
    (hlim : ∀ n, ∀ᵐ w ∂P, Tendsto (fun k => Y n k w) atTop (nhds (g w)))
    (hSq : ∀ n k, Integrable (fun w => (f n k w-Y n k w)^2) P)
    (hVar : ∀ n k, (∫ w, (f n k w-Y n k w)^2 ∂P) ≤ a n*C) :
    ∃ g' : Omega → ℝ, @Measurable Omega ℝ G inferInstance g' ∧ g' =ᵐ[P] g := by
  let _ : MeasurableSpace Omega := m
  have hex (n : ℕ) : ∃ k : ℕ, P.real {w | a n ≤ ‖Y n k w-g w‖} < a n := by
    have hh := tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae (hY n) (hlim n)) (a n) (ha n)
    have he : ∀ᶠ k : ℕ in atTop, P.real {w | a n ≤ ‖Y n k w-g w‖} < a n :=
      hh (eventually_lt_nhds (ha n))
    exact he.exists
  choose K hK using hex
  let Q (n : ℕ) := Y n (K n)
  have hQ : TendstoInMeasure P Q atTop g := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro eps heps
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    · exact Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
    · filter_upwards [hzero (eventually_lt_nhds heps)] with n hn
      change P.real {w | eps ≤ ‖Y n (K n) w-g w‖} ≤ a n
      apply le_trans _ (hK n).le
      apply ENNReal.toReal_mono (measure_ne_top P _)
      apply measure_mono
      intro w hw
      change a n < eps at hn
      change eps ≤ ‖Y n (K n) w-g w‖ at hw
      change a n ≤ ‖Y n (K n) w-g w‖
      exact hn.le.trans hw
  obtain ⟨ns,hm,hAE⟩ := hQ.exists_seq_tendsto_ae
  have hv : Tendsto (fun n => ∫ w, (f (ns n) (K (ns n)) w-
      Y (ns n) (K (ns n)) w)^2 ∂P) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => a (ns n)*C) atTop (nhds 0) from by
        simpa using (hzero.comp hm.tendsto_atTop).mul_const C)
    · intro n
      exact integral_nonneg fun w => sq_nonneg _
    · intro n
      exact hVar _ _
  exact observableVersionOfVanishingMeanSquareError P G hG
    (fun n => f (ns n) (K (ns n))) (fun n => Y (ns n) (K (ns n))) g
    (fun n => hf _ _) (fun n => hY _ _) hAE (fun n => hSq _ _) hv
