-- Prove2me | solution 1 for NullConeJT.ads_coordinate_geodesic_acceleration
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:06:13.974318+00:00
-- url     : https://prove2.me/submissions/4c72c6d7-daa9-49dc-b581-c605da451164

import Theorems.hex_ac.hex_1e.Thm_NullConeJT_global_ads_chart_and_incoming_null_rays
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open NullConeJT

theorem solution (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS)
    (cornerDomain : σS < Real.pi / 2) :
    let e0 : OneForm := fun p => (L / Real.cos p.2, 0)
    let e1 : OneForm := fun p => (0, L / Real.cos p.2)
    let basis : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
    let g := fun (s : ℝ) (a b : Fin 2) => metric e0 e1 (0, s) (basis a) (basis b)
    let inverse := fun (s : ℝ) (a b : Fin 2) => if a = b then (g s a a)⁻¹ else 0
    let metricPartial := fun (s : ℝ) (a b c : Fin 2) => if a = 0 then 0 else deriv (fun t => g t b c) s
    let gamma := fun (s : ℝ) (a b c : Fin 2) =>
      (1/2) * (∑ d : Fin 2, inverse s a d * (metricPartial s b d c + metricPartial s c d b - metricPartial s d b c))
    let accel := fun (s : ℝ) (v : Fin 2 → ℝ) (a : Fin 2) =>
      ∑ b : Fin 2, ∑ c : Fin 2, gamma s a b c * v b * v c
    ∀ s, |s| < Real.pi / 2 →
      (∀ v : Fin 2 → ℝ, accel s v 0 = 2 * Real.tan s * v 0 * v 1 ∧
        accel s v 1 = Real.tan s * (v 0 ^ 2 + v 1 ^ 2)) ∧
      (∀ i : Fin 2, accel s ![1, 1] i = (2 * Real.tan s) * (![1, 1] : Fin 2 → ℝ) i ∧
        accel s ![1, -1] i = (-2 * Real.tan s) * (![1, -1] : Fin 2 → ℝ) i ∧
        accel s ![0, 1] i = Real.tan s * (![0, 1] : Fin 2 → ℝ) i) := by
  dsimp only
  intro s hs
  let e0 : OneForm := fun p => (L / Real.cos p.2, 0)
  let e1 : OneForm := fun p => (0, L / Real.cos p.2)
  let basis : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  let g := fun (t : ℝ) (a b : Fin 2) => metric e0 e1 (0, t) (basis a) (basis b)
  let inverse := fun (t : ℝ) (a b : Fin 2) => if a = b then (g t a a)⁻¹ else 0
  let metricPartial := fun (t : ℝ) (a b c : Fin 2) => if a = 0 then 0 else deriv (fun u => g u b c) t
  let gamma := fun (t : ℝ) (a b c : Fin 2) =>
    (1/2) * (∑ d : Fin 2, inverse t a d * (metricPartial t b d c + metricPartial t c d b - metricPartial t d b c))
  let accel := fun (t : ℝ) (v : Fin 2 → ℝ) (a : Fin 2) =>
    ∑ b : Fin 2, ∑ c : Fin 2, gamma t a b c * v b * v c
  let F : ℝ → ℝ := fun t => L^2 / Real.cos t^2
  have chart := NullConeJT.global_ads_chart_and_incoming_null_rays L σS radius cornerPos cornerDomain
  have h00 (t : ℝ) (ht : |t| < Real.pi / 2) : g t 0 0 = -F t := by
    simpa [g, basis, F] using (chart.1 (0, t) ht).2.1 (1, 0)
  have h11 (t : ℝ) (ht : |t| < Real.pi / 2) : g t 1 1 = F t := by
    simpa [g, basis, F] using (chart.1 (0, t) ht).2.1 (0, 1)
  have h01 (t : ℝ) : g t 0 1 = 0 := by simp [g, basis, metric, e0, e1]
  have h10 (t : ℝ) : g t 1 0 = 0 := by simp [g, basis, metric, e0, e1]
  have hcos : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hs)).ne'
  have f0 : F s ≠ 0 := div_ne_zero (pow_ne_zero _ radius.ne') (pow_ne_zero _ hcos)
  have df : HasDerivAt F (2 * F s * Real.tan s) s := by
    have hd := (hasDerivAt_const s (L^2)).div ((Real.hasDerivAt_cos s).pow 2) (pow_ne_zero _ hcos)
    have hf : F = (fun _ : ℝ => L ^ 2) / (fun t => Real.cos t ^ 2) := by
      funext t
      rfl
    have coef : (0 * (Real.cos s ^ 2) - L^2 * (2 * Real.cos s ^ (2 - 1) * (-Real.sin s))) /
        (Real.cos s ^ 2)^2 = 2 * F s * Real.tan s := by
      simp [F, Real.tan_eq_sin_div_cos]
      field_simp [hcos]
    rw [← coef, hf]
    exact hd
  have nhdsStrip : ∀ᶠ t in nhds s, |t| < Real.pi / 2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hs
  have d00 : deriv (fun t => g t 0 0) s = -(2 * F s * Real.tan s) := by
    have h : (fun t => g t 0 0) =ᶠ[nhds s] fun t => -F t :=
      nhdsStrip.mono fun t ht => h00 t ht
    exact (df.neg.congr_of_eventuallyEq h).deriv
  have d11 : deriv (fun t => g t 1 1) s = 2 * F s * Real.tan s := by
    have h : (fun t => g t 1 1) =ᶠ[nhds s] F := nhdsStrip.mono fun t ht => h11 t ht
    exact (df.congr_of_eventuallyEq h).deriv
  have d01 : deriv (fun t => g t 0 1) s = 0 := by simp [h01]
  have d10 : deriv (fun t => g t 1 0) s = 0 := by simp [h10]
  have acceleration (v : Fin 2 → ℝ) :
      accel s v 0 = 2 * Real.tan s * v 0 * v 1 ∧
      accel s v 1 = Real.tan s * (v 0 ^ 2 + v 1 ^ 2) := by
    constructor <;>
      norm_num [accel, gamma, inverse, metricPartial, Fin.sum_univ_two, h00 s hs, h11 s hs, d00, d01, d10, d11] <;>
      field_simp [f0] <;> ring
  refine ⟨acceleration, ?_⟩
  change ∀ i : Fin 2, accel s ![1, 1] i = (2 * Real.tan s) * (![1, 1] : Fin 2 → ℝ) i ∧
    accel s ![1, -1] i = (-2 * Real.tan s) * (![1, -1] : Fin 2 → ℝ) i ∧
    accel s ![0, 1] i = Real.tan s * (![0, 1] : Fin 2 → ℝ) i
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · rw [(acceleration ![1, 1]).1, (acceleration ![1, -1]).1, (acceleration ![0, 1]).1]
    norm_num
  · rw [(acceleration ![1, 1]).2, (acceleration ![1, -1]).2, (acceleration ![0, 1]).2]
    norm_num
    ring
