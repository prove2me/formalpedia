-- Prove2me | solution 1 for bessel_eq_zero_of_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:31:19.61013+00:00
-- url     : https://prove2.me/submissions/503bbed3-faf9-475b-8149-40afca08ab1f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology
theorem _root_.solution {k : ℝ} {n : ℤ} {R : ℝ} {h h' : ℝ → ℂ}
    (hh : IsBesselSol k n R h h') {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo 0 R) (h0 : h ρ₀ = 0)
    (h0' : h' ρ₀ = 0) : ∀ ρ ∈ Ioo 0 R, h ρ = 0 := by
  intro ρ hρ
  set ε := min ρ ρ₀ / 2 with hε
  have hεpos : 0 < ε := by have := lt_min hρ.1 hρ₀.1; positivity
  have hερ : ε < ρ := by have := min_le_left ρ ρ₀; linarith [lt_min hρ.1 hρ₀.1]
  have hερ₀ : ε < ρ₀ := by have := min_le_right ρ ρ₀; linarith [lt_min hρ.1 hρ₀.1]
  set v : ℝ → ℂ × ℂ → ℂ × ℂ := fun t x =>
    (x.2, -x.2 / t - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (t : ℂ) ^ 2) * x.1) with hv
  set K : ℝ := 1 + 1 / ε + (k ^ 2 + (n : ℝ) ^ 2 / ε ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlip : ∀ t ∈ Ioo ε R, LipschitzOnWith (Real.toNNReal K) (v t) univ := by
    intro t ht
    have ht0 : 0 < t := hεpos.trans ht.1
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK0]
    have hx1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have hx2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
    have hq : ‖(k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (t : ℂ) ^ 2‖ ≤ k ^ 2 + (n : ℝ) ^ 2 / ε ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖(n : ℂ) ^ 2 / (t : ℂ) ^ 2‖ = (n : ℝ) ^ 2 / t ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, sq_abs]
      have e2 : ‖(k : ℂ) ^ 2‖ = k ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e1, e2]
      gcongr
      exact ht.1.le
    have hinv : 1 / t ≤ 1 / ε := by gcongr; exact ht.1.le
    have hd : v t x - v t y = (x.2 - y.2, -(x.2 - y.2) / t -
        ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (t : ℂ) ^ 2) * (x.1 - y.1)) := by
      simp only [hv, Prod.mk_sub_mk]; ring_nf
    rw [hd, Prod.norm_def]
    refine max_le (hx2.trans (le_mul_of_one_le_left (norm_nonneg _) (by
      have : 0 ≤ 1 / ε := by positivity
      have : 0 ≤ k ^ 2 + (n : ℝ) ^ 2 / ε ^ 2 := by positivity
      linarith))) ?_
    calc ‖-(x.2 - y.2) / (t : ℂ) - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (t : ℂ) ^ 2) * (x.1 - y.1)‖
        ≤ ‖x.2 - y.2‖ * (1 / t) +
          ‖(k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (t : ℂ) ^ 2‖ * ‖x.1 - y.1‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
            div_eq_mul_one_div]
      _ ≤ ‖x - y‖ * (1 / ε) + (k ^ 2 + (n : ℝ) ^ 2 / ε ^ 2) * ‖x - y‖ := by gcongr
      _ ≤ K * ‖x - y‖ := by rw [hK]; nlinarith [norm_nonneg (x - y)]
  have hsol : ∀ t ∈ Ioo ε R, HasDerivAt (fun t => (h t, h' t)) (v t (h t, h' t)) t ∧
      (h t, h' t) ∈ (univ : Set (ℂ × ℂ)) := by
    intro t ht
    obtain ⟨a, b⟩ := hh t ⟨hεpos.trans ht.1, ht.2⟩
    exact ⟨a.prodMk b, trivial⟩
  have hzero : ∀ t ∈ Ioo ε R, HasDerivAt (fun _ : ℝ => ((0 : ℂ), (0 : ℂ)))
      (v t ((fun _ : ℝ => ((0 : ℂ), (0 : ℂ))) t)) t ∧ ((0 : ℂ), (0 : ℂ)) ∈ (univ : Set (ℂ × ℂ)) := by
    intro t _
    refine ⟨?_, trivial⟩
    convert! hasDerivAt_const t ((0 : ℂ), (0 : ℂ)) using 1
    simp [v]
  have := ODE_solution_unique_of_mem_Ioo hlip ⟨hερ₀, hρ₀.2⟩ hsol hzero (by simp [h0, h0'])
    ⟨hερ, hρ.2⟩
  simpa using congrArg Prod.fst this
