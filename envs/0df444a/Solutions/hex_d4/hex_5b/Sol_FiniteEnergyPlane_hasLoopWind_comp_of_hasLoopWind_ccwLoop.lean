-- Prove2me | solution 1 for FiniteEnergyPlane.hasLoopWind_comp_of_hasLoopWind_ccwLoop
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T16:57:18.615185+00:00
-- url     : https://prove2.me/submissions/dbb9f6dd-0b29-4e02-b9e4-4b40c124b557

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Theorems.hex_6d.hex_46.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.hex_58.hex_87.Thm_FiniteEnergyPlane_exists_int_forall_mem_Ioo_of_forall_ne



namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- The angle of a loop winding once is `2π`-quasi-periodic. -/
theorem crxz_angle_add_one {f : ℝ → ℂ} (hf : HasLoopWind f 1) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t, f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      ∀ t, θ (t + 1) = θ t + 2 * π := by
  obtain ⟨hfc, hper, hf0, θ, hθc, hθ, hθk⟩ := hf
  have hpi := Real.pi_pos
  have hint : ∀ t, ∃ n : ℤ, θ (t + 1) - θ t = 2 * π * n := by
    intro t
    have hn : (‖f t‖ : ℂ) ≠ 0 := by simpa using hf0 t
    have he : Complex.exp ((θ (t + 1) : ℂ) * Complex.I) = Complex.exp ((θ t : ℂ) * Complex.I) := by
      have h1 := hθ (t + 1)
      rw [hper t] at h1
      exact mul_left_cancel₀ hn (h1.symm.trans (hθ t))
    have he1 : Complex.exp (((θ (t + 1) - θ t : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he1
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have havoid : ∀ t, ∀ m : ℤ, θ (t + 1) - θ t ≠ π + m * (2 * π) := by
    intro t m h
    obtain ⟨n, hn⟩ := hint t
    rw [hn] at h
    have h2 : (2 : ℝ) * (n - m) = 2 * m - 2 * m + 1 := by nlinarith
    have h3 : (2 : ℝ) * (n - m) = 1 := by linarith
    have h4 : (2 : ℤ) * (n - m) = 1 := by exact_mod_cast h3
    omega
  obtain ⟨m, hm⟩ := exists_int_forall_mem_Ioo_of_forall_ne (fun t => θ (t + 1) - θ t)
    ((hθc.comp (continuous_id.add continuous_const)).sub hθc) π (2 * π) (by positivity) havoid
  have hsmall : ∀ t, |θ (t + 1) - θ t - (θ 1 - θ 0)| < 2 * π := by
    intro t
    have h0 := hm 0
    have ht := hm t
    simp only [zero_add] at h0
    rw [abs_lt]
    constructor <;> nlinarith [h0.1, h0.2, ht.1, ht.2]
  have hconst : ∀ t, θ (t + 1) - θ t = θ 1 - θ 0 := by
    intro t
    obtain ⟨n, hn⟩ := hint t
    have h0 : θ 1 - θ 0 = 2 * π * (1 : ℤ) := hθk
    have hs := hsmall t
    rw [hn, h0, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hs
    have h1 : |((n : ℝ) - (1 : ℤ))| < 1 := by
      by_contra hc
      push_neg at hc
      nlinarith
    have h2 : |n - 1| < 1 := by exact_mod_cast h1
    have : n = 1 := by rw [abs_lt] at h2; omega
    rw [hn, h0, this]
  refine ⟨θ, hθc, hθ, fun t => ?_⟩
  have := hconst t
  rw [hθk] at this
  push_cast at this
  linarith

/-- Let `U ⊆ ℂ` be convex and let `G : ℂ → ℂ` be continuous and nonvanishing on `U \ {z₀}`. If the
circle of radius `τ > 0` about `z₀` lies in `U` and `G` has winding number `k` along it, then `G` has
winding number `k` along every loop `c` in `U` that winds once around `z₀`. -/
theorem hasLoopWind_comp_of_hasLoopWind_ccwLoop_aux (G : ℂ → ℂ) (U : Set ℂ) (hU : Convex ℝ U)
    (z₀ : ℂ) (τ : ℝ) (hτ : 0 < τ) (hτU : sphere z₀ τ ⊆ U)
    (hG : ContinuousOn G (U \ {z₀})) (hG0 : ∀ z ∈ U, z ≠ z₀ → G z ≠ 0) {k : ℤ}
    (hk : HasLoopWind (fun t => G (z₀ + ccwLoop τ t)) k) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ U)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => G (c t)) k := by
  have hcc : Continuous c := by
    have := hw.1.add (continuous_const (y := z₀))
    convert this using 1; funext t; simp
  have hcp : Function.Periodic c 1 := fun t => by
    have := hw.2.1 t; simpa using this
  have hc0 : ∀ t, c t - z₀ ≠ 0 := hw.2.2.1
  obtain ⟨θ, hθc, hθ, hθp⟩ := crxz_angle_add_one hw
  have hpi := Real.pi_pos
  set E : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * Complex.I) with hE
  have hEc : Continuous E := by
    simp only [hE]; fun_prop
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I x
  have hEp : ∀ x, E (x + 2 * π) = E x := by
    intro x
    simp only [hE]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  have hne : ∀ (s : ℝ) (x : ℝ), 0 < s → z₀ + (s : ℂ) * E x ≠ z₀ := by
    intro s x hs h
    have : (s : ℂ) * E x = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hs.ne' (by exact_mod_cast h1)
    · have := hEn x; rw [h1, norm_zero] at this; exact zero_ne_one this
  have hsph : ∀ x, z₀ + (τ : ℂ) * E x ∈ U := by
    intro x
    apply hτU
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, hEn, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  -- Stage B: rotate the angle `2πt` of the circle into `θ t`
  let ψ : ℝ → ℝ → ℝ := fun l t => (1 - l) * (2 * π * t) + l * θ t
  have hψc : Continuous (fun p : ℝ × ℝ => ψ p.1 p.2) := by
    simp only [ψ]; fun_prop
  have hψp : ∀ l t, ψ l (t + 1) = ψ l t + 2 * π := by
    intro l t; simp only [ψ]; rw [hθp]; ring
  let FB : ℝ → ℝ → ℂ := fun l t => G (z₀ + (τ : ℂ) * E (ψ l t))
  have hFB0 : FB 0 = fun t => G (z₀ + ccwLoop τ t) := by
    funext t; simp only [FB, ψ, hE, ccwLoop]; congr 3; push_cast; ring
  have hB : ∀ l ∈ Set.Icc (0 : ℝ) 1, HasLoopWind (FB l) k := by
    refine hasLoopWind_of_continuousOn_family FB ?_ ?_ ?_ (hFB0 ▸ hk)
    · apply Continuous.continuousOn
      exact hG.comp_continuous (continuous_const.add (continuous_const.mul (hEc.comp hψc)))
        (fun p => ⟨hsph _, hne τ _ hτ⟩)
    · intro l _ t
      simp only [FB]; rw [hψp, hEp]
    · intro l _ t
      exact hG0 _ (hsph _) (hne τ _ hτ)
  have hB1 : HasLoopWind (fun t => G (z₀ + (τ : ℂ) * E (θ t))) k := by
    have := hB 1 ⟨zero_le_one, le_rfl⟩
    convert this using 2 with t
    simp [FB, ψ]
  -- Stage A: move radially from the circle to `c`
  let ρ : ℝ → ℝ → ℝ := fun l t => (1 - l) * τ + l * ‖c t - z₀‖
  have hρpos : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ t, 0 < ρ l t := by
    intro l hl t
    have h1 : 0 < ‖c t - z₀‖ := norm_pos_iff.2 (hc0 t)
    rcases eq_or_lt_of_le hl.2 with h | h
    · subst h; simp [ρ, h1]
    · have : 0 < 1 - l := by linarith
      have := mul_pos this hτ
      have := mul_nonneg hl.1 h1.le
      simp only [ρ]; linarith
  have hpolar : ∀ t, c t = z₀ + ((‖c t - z₀‖ : ℝ) : ℂ) * E (θ t) := by
    intro t; have := hθ t; simp only [hE]; rw [← this]; ring
  have hmemA : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ t, z₀ + (ρ l t : ℂ) * E (θ t) ∈ U := by
    intro l hl t
    have h := hU (hsph (θ t)) (hc t) (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l) hl.1
      (by ring : (1 - l) + l = 1)
    convert h using 1
    rw [Complex.real_smul, Complex.real_smul, hpolar t]
    simp only [ρ]; push_cast; ring
  let FA : ℝ → ℝ → ℂ := fun l t => G (z₀ + (ρ l t : ℂ) * E (θ t))
  have hA : ∀ l ∈ Set.Icc (0 : ℝ) 1, HasLoopWind (FA l) k := by
    refine hasLoopWind_of_continuousOn_family FA ?_ ?_ ?_ ?_
    · have hρc : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2) := by
        simp only [ρ]
        have : Continuous (fun p : ℝ × ℝ => ‖c p.2 - z₀‖) :=
          ((hcc.comp continuous_snd).sub continuous_const).norm
        fun_prop
      have hcont : Continuous (fun p : ℝ × ℝ => z₀ + (ρ p.1 p.2 : ℂ) * E (θ p.2)) :=
        continuous_const.add ((Complex.continuous_ofReal.comp hρc).mul
          (hEc.comp (hθc.comp continuous_snd)))
      refine (hG.comp hcont.continuousOn ?_)
      rintro ⟨l, t⟩ ⟨hl, -⟩
      exact ⟨hmemA l hl t, hne _ _ (hρpos l hl t)⟩
    · intro l _ t
      simp only [FA, ρ]; rw [hθp, hEp, hcp t]
    · intro l hl t
      exact hG0 _ (hmemA l hl t) (hne _ _ (hρpos l hl t))
    · convert hB1 using 2 with t
      simp [FA, ρ]
  have := hA 1 ⟨zero_le_one, le_rfl⟩
  convert this using 2 with t
  simp only [FA, ρ]
  congr 1
  refine (hpolar t).trans ?_
  push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution (G : ℂ → ℂ) (U : Set ℂ) (hU : Convex ℝ U)
    (z₀ : ℂ) (τ : ℝ) (hτ : 0 < τ) (hτU : sphere z₀ τ ⊆ U)
    (hG : ContinuousOn G (U \ {z₀})) (hG0 : ∀ z ∈ U, z ≠ z₀ → G z ≠ 0) {k : ℤ}
    (hk : HasLoopWind (fun t => G (z₀ + ccwLoop τ t)) k) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ U)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => G (c t)) k :=
  hasLoopWind_comp_of_hasLoopWind_ccwLoop_aux G U hU z₀ τ hτ hτU hG hG0 hk c hc hw
