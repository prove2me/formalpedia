-- Prove2me | solution 1 for GlobalTheory.genDirichlet_landau_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:38:15.260267+00:00
-- url     : https://prove2.me/submissions/2df0433a-de2c-4bfe-81c0-67dfb39f5d9f

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
import Theorems.hex_1a.hex_37.Thm_GlobalTheory_genDirichlet_summable_of_le
import Theorems.hex_55.hex_4e.Thm_GlobalTheory_genDirichlet_differentiableOn
import Theorems.hex_7f.hex_53.Thm_GlobalTheory_genDirichlet_hasSum_iteratedDeriv
import Theorems.hex_62.hex_76.Thm_GlobalTheory_genDirichlet_eqOn_ball_inter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} (a l : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i)
    (F : ℂ → ℂ) (x₀ T : ℝ) (hT : x₀ < T) (hFa : AnalyticAt ℂ F (T : ℂ))
    (hP : ∀ y : ℝ, T < y → HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * y)) (F y)) :
    ∃ t, x₀ ≤ t ∧ t < T ∧
      ∀ y : ℝ, t < y → HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * y)) (F y) := by
  obtain ⟨r, hr, hFr⟩ := hFa.exists_ball_analyticOnNhd
  have hFd : DifferentiableOn ℂ F (Metric.ball (T : ℂ) r) := hFr.differentiableOn
  have hrealT : ∀ y : ℝ, T < y → Summable (fun i => a i * Real.exp (-(l i) * y)) := by
    intro y hy
    have := (hP y hy).summable
    rw [← Complex.summable_ofReal]
    convert this using 2
    push_cast; rfl
  obtain ⟨δ, hδ0, hδr, hδT⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r / 4 ∧ δ ≤ (T - x₀) / 2 :=
    ⟨min (r / 4) ((T - x₀) / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have hΦT := genDirichlet_differentiableOn a l ha hl T hrealT
  have hEq1 := genDirichlet_eqOn_ball_inter hr le_rfl hFd hΦT
    (fun y hy _ => ((hP y hy).tsum_eq).symm)
  have hU : IsOpen (Metric.ball (T : ℂ) r ∩ {z : ℂ | T < z.re}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hcm : ((T + δ : ℝ) : ℂ) ∈ Metric.ball (T : ℂ) r ∩ {z : ℂ | T < z.re} := by
    constructor
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · show T < ((T + δ : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; linarith
  have hev : F =ᶠ[𝓝 ((T + δ : ℝ) : ℂ)]
      (fun z : ℂ => ∑' i, (a i : ℂ) * Complex.exp (-(l i : ℂ) * z)) := by
    filter_upwards [hU.mem_nhds hcm] with z hz using hEq1 z hz
  have hΦsum : ∀ s : ℂ, T < s.re → HasSum (fun i => (a i : ℂ) * Complex.exp (-(l i : ℂ) * s))
      ((fun z : ℂ => ∑' i, (a i : ℂ) * Complex.exp (-(l i : ℂ) * z)) s) :=
    fun s hs => (genDirichlet_summable_of_le a l ha hl (hrealT s.re hs) le_rfl).hasSum
  have hder : ∀ n : ℕ, HasSum (fun i => (a i : ℂ) * (-(l i : ℂ)) ^ n *
      Complex.exp (-(l i : ℂ) * ((T + δ : ℝ) : ℂ))) (iteratedDeriv n F ((T + δ : ℝ) : ℂ)) := by
    intro n
    rw [hev.iteratedDeriv_eq n]
    exact genDirichlet_hasSum_iteratedDeriv a l _ ha hl T hΦsum n _
      (by rw [Complex.ofReal_re]; linarith)
  have hball : Metric.ball ((T + δ : ℝ) : ℂ) (r - δ) ⊆ Metric.ball (T : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hd : dist ((T + δ : ℝ) : ℂ) (T : ℂ) = δ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left, abs_of_pos hδ0]
    calc dist z T ≤ dist z ((T + δ : ℝ) : ℂ) + dist ((T + δ : ℝ) : ℂ) (T : ℂ) := dist_triangle _ _ _
      _ < r := by linarith
  have hz : ((T - δ : ℝ) : ℂ) ∈ Metric.ball ((T + δ : ℝ) : ℂ) (r - δ) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show T - δ - (T + δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hTay := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball (hFd.mono hball) hz)
  have hj : ∀ j, HasSum (fun n : ℕ => a j * Real.exp (-(l j) * (T + δ)) *
      ((2 * δ * l j) ^ n / n.factorial)) (a j * Real.exp (-(l j) * (T - δ))) := by
    intro j
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (2 * δ * l j)).mul_left
      (a j * Real.exp (-(l j) * (T + δ)))
    rw [← Real.exp_eq_exp_ℝ] at h1
    have e1 : a j * Real.exp (-(l j) * (T + δ)) * Real.exp (2 * δ * l j)
        = a j * Real.exp (-(l j) * (T - δ)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e1] at h1
    exact h1
  have hsumT : Summable (fun i => a i * Real.exp (-(l i) * (T - δ))) := by
    refine summable_of_sum_le (fun i => mul_nonneg (ha i) (Real.exp_pos _).le)
      (c := (F ((T - δ : ℝ) : ℂ)).re) (fun S => ?_)
    refine hasSum_le (fun n => ?_) (hasSum_sum (fun j _ => hj j)) hTay
    have h2 := (hder n).mul_left ((n.factorial : ℂ)⁻¹ * (((T - δ : ℝ) : ℂ) - ((T + δ : ℝ) : ℂ)) ^ n)
    have h3 := Complex.hasSum_re h2
    have e : ∀ j, ((n.factorial : ℂ)⁻¹ * (((T - δ : ℝ) : ℂ) - ((T + δ : ℝ) : ℂ)) ^ n *
        ((a j : ℂ) * (-(l j : ℂ)) ^ n * Complex.exp (-(l j : ℂ) * ((T + δ : ℝ) : ℂ)))).re
        = a j * Real.exp (-(l j) * (T + δ)) * ((2 * δ * l j) ^ n / n.factorial) := by
      intro j
      rw [← Complex.ofReal_re (a j * Real.exp (-(l j) * (T + δ)) * ((2 * δ * l j) ^ n / n.factorial))]
      congr 1
      push_cast
      have : (2 * (δ : ℂ) * (l j : ℂ)) ^ n = ((T : ℂ) - δ - (T + δ)) ^ n * (-(l j : ℂ)) ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [this]; ring
    simp only [e] at h3
    have h4 := sum_le_hasSum S (fun j _ => by have := ha j; have := hl j; positivity) h3
    simpa only [smul_eq_mul, mul_assoc] using h4
  have hrealTd : ∀ y : ℝ, T - δ < y → Summable (fun i => a i * Real.exp (-(l i) * y)) := by
    intro y hy
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (ha i) (Real.exp_pos _).le)
      (fun i => ?_) hsumT
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hl i])) (ha i)
  have hΦTd := genDirichlet_differentiableOn a l ha hl (T - δ) hrealTd
  have hEq2 := genDirichlet_eqOn_ball_inter hr (by linarith) hFd hΦTd
    (fun y hy _ => ((hP y hy).tsum_eq).symm)
  refine ⟨T - δ, by linarith, by linarith, fun y hy => ?_⟩
  rcases lt_or_ge T y with hyT | hyT
  · exact hP y hyT
  · have hs := (genDirichlet_summable_of_le a l ha hl (hrealTd y hy)
      (show y ≤ (y : ℂ).re by rw [Complex.ofReal_re])).hasSum
    have hmem : (y : ℂ) ∈ Metric.ball (T : ℂ) r ∩ {z : ℂ | T - δ < z.re} := by
      constructor
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      · show T - δ < (y : ℂ).re
        rw [Complex.ofReal_re]; exact hy
    rw [hEq2 y hmem]
    exact hs
end GlobalTheory
