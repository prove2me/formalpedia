-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.shiftCommutator_gainsDerivativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:32:45.990601+00:00
-- url     : https://prove2.me/submissions/daaa29e2-0cc0-46c4-a7b3-6759da0f6ac5

import Theorems.hex_59.hex_5f.Thm_Kyprianou_Ch08_StageB_causalCommutator_hasContinuousDerivV1
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

open Kyprianou.Ch08.StageB
open scoped ContDiff

private theorem hasDerivAt_shiftCommutatorV1
    (H χ χ' u u' : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hH : Integrable H volume) (hHm : Measurable H)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (hχbd : ∀ x, ‖χ x‖ ≤ C) (hχ'bd : ∀ x, ‖χ' x‖ ≤ C)
    (hubd : ∀ x, ‖u x‖ ≤ C) (hu'bd : ∀ x, ‖u' x‖ ≤ C)
    (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ t : ℝ, H t * (χ z - χ (z-t)) * u (z-t))
      ((∫ t : ℝ, H t * (χ' x - χ' (x-t)) * u (x-t)) +
       (∫ t : ℝ, H t * (χ x - χ (x-t)) * u' (x-t))) x := by
  let U (z t : ℝ) := H t * (χ z - χ (z-t)) * u (z-t)
  let P (z t : ℝ) := H t * (χ' z - χ' (z-t)) * u (z-t)
  let Q (z t : ℝ) := H t * (χ z - χ (z-t)) * u' (z-t)
  have hχc : Continuous χ := continuous_iff_continuousAt.mpr fun z => (hχ z).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun z => (hu z).continuousAt
  have hSub (z : ℝ) : Measurable (fun t : ℝ => z-t) := measurable_const.sub measurable_id
  have hUm (z : ℝ) : Measurable (U z) :=
    (hHm.mul (measurable_const.sub (hχc.measurable.comp (hSub z)))).mul
      (huc.measurable.comp (hSub z))
  have hPm (z : ℝ) : Measurable (P z) :=
    (hHm.mul (measurable_const.sub (hχ'.measurable.comp (hSub z)))).mul
      (huc.measurable.comp (hSub z))
  have hQm (z : ℝ) : Measurable (Q z) :=
    (hHm.mul (measurable_const.sub (hχc.measurable.comp (hSub z)))).mul
      (hu'.measurable.comp (hSub z))
  have hBd (f g : ℝ → ℝ) (hf : ∀ x, ‖f x‖ ≤ C) (hg : ∀ x, ‖g x‖ ≤ C)
      (z t : ℝ) : ‖H t * (f z - f (z-t)) * g (z-t)‖ ≤ ‖H t‖ * ((C+C)*C) := by
    rw [norm_mul, norm_mul, mul_assoc]
    gcongr
    · exact (norm_sub_le _ _).trans (add_le_add (hf z) (hf (z-t)))
    · exact hg (z-t)
  have hHi : Integrable (fun t : ℝ => ‖H t‖ * ((C+C)*C)) volume :=
    hH.norm.mul_const _
  have hPi : Integrable (P x) volume := hHi.mono' (hPm x).aestronglyMeasurable
    (Eventually.of_forall (hBd χ' u hχ'bd hubd x))
  have hQi : Integrable (Q x) volume := hHi.mono' (hQm x).aestronglyMeasurable
    (Eventually.of_forall (hBd χ u' hχbd hu'bd x))
  have hUdi (z t : ℝ) : HasDerivAt (fun v => U v t) ((P z + Q z) t) z := by
    have hshift : HasDerivAt (fun v : ℝ => v-t) 1 z := (hasDerivAt_id z).sub_const t
    have hχs : HasDerivAt (fun v : ℝ => χ (v-t)) (χ' (z-t)) z := by
      simpa only [Function.comp_def, mul_one] using (hχ (z-t)).comp z hshift
    have hus : HasDerivAt (fun v : ℝ => u (v-t)) (u' (z-t)) z := by
      simpa only [Function.comp_def, mul_one] using (hu (z-t)).comp z hshift
    exact (((hχ z).sub hχs).const_mul (H t)).mul hus
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (F := U) (F' := fun z => P z + Q z) (x₀ := x)
    (s := univ) (bound := fun t : ℝ => ‖H t‖ * ((C+C)*C) + ‖H t‖ * ((C+C)*C))
    univ_mem (Eventually.of_forall fun z => (hUm z).aestronglyMeasurable)
    (hHi.mono' (hUm x).aestronglyMeasurable (Eventually.of_forall (hBd χ u hχbd hubd x)))
    ((hPm x).add (hQm x)).aestronglyMeasurable
    (Eventually.of_forall fun t z _ =>
      (norm_add_le _ _).trans (add_le_add (hBd χ' u hχ'bd hubd z t)
        (hBd χ u' hχbd hu'bd z t))) (hHi.add hHi)
    (Eventually.of_forall fun t z _ => hUdi z t)).2
  rw [show (∫ t : ℝ, (P x + Q x) t) = (∫ t : ℝ, P x t) + (∫ t : ℝ, Q x t)
    from integral_add hPi hQi] at hh
  exact hh

private noncomputable def shiftCommutatorV1 (H χ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, H t * (χ x - χ (x-t)) * u (x-t)

theorem solution
    (H : ℝ → ℝ) (hH : Integrable H volume) (hHm : Measurable H)
    (hHz : ∀ z ≤ 0, H z = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWeighted : ContinuousAt (fun x : ℝ => x * H x) 0)
    (hWI : Integrable (fun x : ℝ => x * deriv H x) volume)
    (n : ℕ) (χ u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hχ : ContDiff ℝ ((n : ℕ∞ω) + 1) χ) (hu : ContDiff ℝ n u)
    (hχbd : ∀ k ≤ n+1, ∀ x, ‖iteratedDeriv k χ x‖ ≤ C)
    (hubd : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k u x‖ ≤ C) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) (fun x : ℝ => ∫ t : ℝ, H t * (χ x - χ (x-t)) * u (x-t)) := by
  change ContDiff ℝ ((n : ℕ∞ω) + 1) (shiftCommutatorV1 H χ u)
  induction n generalizing χ u with
  | zero =>
    have hχ1 : ContDiff ℝ 1 χ := by simpa only [CharP.cast_eq_zero, zero_add] using hχ
    have hχD := contDiff_one_iff_deriv.mp hχ1
    have hL (x z : ℝ) : ‖χ x - χ z‖ ≤ C * ‖x-z‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun y _ => hχD.1 y)
        (fun y _ => by simpa only [iteratedDeriv_one] using hχbd 1 (by simp) y)
        (mem_univ z) (mem_univ x)
    have h := causalCommutator_hasContinuousDerivV1 H χ (deriv χ) u C C C C hC hC hC
      hH hHm hHz hHd hWeighted hWI (fun x => (hχD.1 x).hasDerivAt) hχD.2 hL
      (fun x => by simpa only [iteratedDeriv_zero] using hχbd 0 (by simp) x)
      (fun x => by simpa only [iteratedDeriv_one] using hχbd 1 (by simp) x)
      hu.continuous (fun x => by simpa only [iteratedDeriv_zero] using hubd 0 (by simp) x)
    have hEq (x : ℝ) : shiftCommutatorV1 H χ u x = ∫ y : ℝ, H (x-y) * (χ x-χ y) * u y := by
      unfold shiftCommutatorV1
      rw [← integral_sub_left_eq_self (fun y : ℝ => H (x-y) * (χ x-χ y) * u y) volume x]
      simp only [sub_sub_cancel]
    simpa only [CharP.cast_eq_zero, zero_add] using (funext hEq) ▸ h
  | succ n ih =>
    have hχs : ContDiff ℝ (((n : ℕ∞ω) + 1) + 1) χ := by
      simpa only [Nat.cast_succ] using hχ
    have hus : ContDiff ℝ ((n : ℕ∞ω) + 1) u := by
      simpa only [Nat.cast_succ] using hu
    have hχd := (contDiff_succ_iff_deriv.mp hχs)
    have hud := (contDiff_succ_iff_deriv.mp hus)
    have p₁ : ContDiff ℝ ((n : ℕ∞ω) + 1) (shiftCommutatorV1 H (deriv χ) u) := by
      apply ih (deriv χ) u hχd.2.2 (hu.of_le (by exact_mod_cast Nat.le_succ n))
      · intro k hk x
        simpa only [iteratedDeriv_succ'] using hχbd (k+1) (Nat.succ_le_succ hk) x
      · exact fun j hj => hubd j (hj.trans (Nat.le_succ n))
    have p₂ : ContDiff ℝ ((n : ℕ∞ω) + 1) (shiftCommutatorV1 H χ (deriv u)) := by
      apply ih χ (deriv u) (hχs.of_le (le_add_of_nonneg_right (by simp))) hud.2.2
      · exact fun j hj => hχbd j (hj.trans (Nat.le_succ (n+1)))
      · intro k hk x
        simpa only [iteratedDeriv_succ'] using hubd (k+1) (Nat.succ_le_succ hk) x
    have hStep (x : ℝ) : HasDerivAt (shiftCommutatorV1 H χ u)
        ((shiftCommutatorV1 H (deriv χ) u + shiftCommutatorV1 H χ (deriv u)) x) x :=
      hasDerivAt_shiftCommutatorV1 H χ (deriv χ) u (deriv u) C hC hH hHm
        (fun x => (hχd.1 x).hasDerivAt) hχd.2.2.continuous
        (fun x => (hud.1 x).hasDerivAt) hud.2.2.continuous
        (fun x => by simpa only [iteratedDeriv_zero] using hχbd 0 (by simp) x)
        (fun x => by simpa only [iteratedDeriv_one] using hχbd 1 (by simp) x)
        (fun x => by simpa only [iteratedDeriv_zero] using hubd 0 (by simp) x)
        (fun x => by simpa only [iteratedDeriv_one] using hubd 1 (by simp) x) x
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hStep x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [show deriv (shiftCommutatorV1 H χ u) = _ from funext fun x => (hStep x).deriv]
      exact p₁.add p₂

