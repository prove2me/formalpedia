-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_exp_mean_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:12:17.273593+00:00
-- url     : https://prove2.me/submissions/24e294df-0ffe-4cf3-9349-000e1f17e558

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_d3.hex_08.Thm_PriorAgnosticAgg_RegGen_exp_mean
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

namespace R01Exp

lemma expmean_mono {k₁ k₂ : ℝ} (hk : 0 < k₁) (hk₂ : k₁ ≤ k₂) (a b : ℝ) :
    Real.log ((Real.exp (k₁ * a) + Real.exp (k₁ * b)) / 2) / k₁
      ≤ Real.log ((Real.exp (k₂ * a) + Real.exp (k₂ * b)) / 2) / k₂ := by
  have hk2 : 0 < k₂ := lt_of_lt_of_le hk hk₂
  have hp : 1 ≤ k₂ / k₁ := by rw [le_div_iff₀ hk]; linarith
  have h := (convexOn_rpow hp).2 (Set.mem_Ici.2 (Real.exp_pos (k₁ * a)).le)
    (Set.mem_Ici.2 (Real.exp_pos (k₁ * b)).le)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e1 : Real.exp (k₁ * a) ^ (k₂ / k₁) = Real.exp (k₂ * a) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have e2 : Real.exp (k₁ * b) ^ (k₂ / k₁) = Real.exp (k₂ * b) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  rw [e1, e2] at h
  have hS : 0 < (Real.exp (k₁ * a) + Real.exp (k₁ * b)) / 2 := by positivity
  have h' : ((Real.exp (k₁ * a) + Real.exp (k₁ * b)) / 2) ^ (k₂ / k₁)
      ≤ (Real.exp (k₂ * a) + Real.exp (k₂ * b)) / 2 := by
    calc ((Real.exp (k₁ * a) + Real.exp (k₁ * b)) / 2) ^ (k₂ / k₁)
        = (1 / 2 * Real.exp (k₁ * a) + 1 / 2 * Real.exp (k₁ * b)) ^ (k₂ / k₁) := by ring_nf
      _ ≤ 1 / 2 * Real.exp (k₂ * a) + 1 / 2 * Real.exp (k₂ * b) := h
      _ = _ := by ring
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hS _) h'
  rw [Real.log_rpow hS] at hl
  rw [div_le_div_iff₀ hk hk2]
  have : k₂ / k₁ * Real.log ((Real.exp (k₁ * a) + Real.exp (k₁ * b)) / 2) * k₁
      = k₂ * Real.log ((Real.exp (k₁ * a) + Real.exp (k₁ * b)) / 2) := by field_simp
  nlinarith

lemma expmean_neg (k a b : ℝ) (hk : k ≠ 0) :
    1 - Real.log ((Real.exp (k * (1 - a)) + Real.exp (k * (1 - b))) / 2) / k
      = Real.log ((Real.exp (-k * a) + Real.exp (-k * b)) / 2) / (-k) := by
  have h : (Real.exp (k * (1 - a)) + Real.exp (k * (1 - b))) / 2
      = Real.exp k * ((Real.exp (-k * a) + Real.exp (-k * b)) / 2) := by
    rw [mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hp : 0 < (Real.exp (-k * a) + Real.exp (-k * b)) / 2 := by positivity
  rw [h, Real.log_mul (Real.exp_pos k).ne' hp.ne', Real.log_exp]
  field_simp; ring

lemma expmean_eq (k a b : ℝ) (hk : k ≠ 0) : Real.log ((Real.exp (k * a) + Real.exp (k * b)) / 2) / k
    = (a + b) / 2 + Real.log (Real.cosh (k * (a - b) / 2)) / k := by
  have e1 : Real.exp (k * a) = Real.exp (k * (a + b) / 2) * Real.exp (k * (a - b) / 2) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (k * b) = Real.exp (k * (a + b) / 2) * Real.exp (-(k * (a - b) / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h : (Real.exp (k * a) + Real.exp (k * b)) / 2 = Real.exp (k * (a + b) / 2) * Real.cosh (k * (a - b) / 2) := by
    rw [Real.cosh_eq, e1, e2]; ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  field_simp

lemma expmean_diag (k a : ℝ) (hk : k ≠ 0) : Real.log ((Real.exp (k * a) + Real.exp (k * a)) / 2) / k = a := by
  rw [show (Real.exp (k * a) + Real.exp (k * a)) / 2 = Real.exp (k * a) by ring, Real.log_exp]
  field_simp

lemma cosh_ge (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have h : Real.cosh u = 1 + 2 * Real.sinh (u / 2) ^ 2 := by
    rw [show u = 2 * (u / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring_nf
  rw [h]
  rcases le_total 0 u with hu | hu
  · have := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ u / 2)
    nlinarith
  · have := Real.sinh_le_self_iff.2 (by linarith : u / 2 ≤ 0)
    nlinarith

lemma logcosh_ge (u : ℝ) : u ^ 2 / (2 + u ^ 2) ≤ Real.log (Real.cosh u) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (Real.cosh_pos u)
  have h2 := cosh_ge u
  have h3 : (Real.cosh u)⁻¹ ≤ (1 + u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h2
  have e : 1 - (1 + u ^ 2 / 2)⁻¹ = u ^ 2 / (2 + u ^ 2) := by field_simp; ring
  linarith

lemma F_pos {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    1 / 4 < 2 * (1 / 4 - δ / 200) ^ 2 + 2 * (1 / 4 - δ / 200) *
      (1 / 2 + (6 + δ) * δ / (400 + (6 + δ) ^ 2 * δ)) ^ 2 := by
  have hD : 0 < δ ^ 3 + 12 * δ ^ 2 + 36 * δ + 400 := by positivity
  have e : 2 * (1 / 4 - δ / 200) ^ 2 + 2 * (1 / 4 - δ / 200) * (1 / 2 + (6 + δ) * δ / (400 + (6 + δ) ^ 2 * δ)) ^ 2
      - 1 / 4 = δ ^ 2 * (δ ^ 6 - 126 * δ ^ 5 - 3584 * δ ^ 4 - 24536 * δ ^ 3 - 72704 * δ ^ 2 - 536000 * δ + 1880000)
        / (20000 * (δ ^ 3 + 12 * δ ^ 2 + 36 * δ + 400) ^ 2) := by
    have : (400 + (6 + δ) ^ 2 * δ) = δ ^ 3 + 12 * δ ^ 2 + 36 * δ + 400 := by ring
    rw [this]; field_simp; ring
  have hH : 0 < δ ^ 6 - 126 * δ ^ 5 - 3584 * δ ^ 4 - 24536 * δ ^ 3 - 72704 * δ ^ 2 - 536000 * δ + 1880000 := by
    have h2 : δ ^ 2 ≤ 1 := by nlinarith
    have h3 : δ ^ 3 ≤ 1 := by nlinarith
    have h4 : δ ^ 4 ≤ 1 := by nlinarith
    have h5 : δ ^ 5 ≤ 1 := by nlinarith
    nlinarith [pow_pos δ0 6]
  have : 0 < δ ^ 2 * (δ ^ 6 - 126 * δ ^ 5 - 3584 * δ ^ 4 - 24536 * δ ^ 3 - 72704 * δ ^ 2 - 536000 * δ + 1880000)
        / (20000 * (δ ^ 3 + 12 * δ ^ 2 + 36 * δ + 400) ^ 2) := by positivity
  linarith

end R01Exp

/-- **Exponential means `M_k` with `|k| > 6` are not minimax over known-`{0,1}` structures.** -/
lemma Reg01_exp_mean_gt (k : ℝ) (hk : 6 < |k|) :
    ((1 / 4 : ℝ) : EReal) <
      Reg.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  -- positive case
  have pos : ∀ k : ℝ, 6 < k → ((1 / 4 : ℝ) : EReal) <
      Reg.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
    intro k hk6
    set M : ℝ → ℝ → ℝ := fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k with hM
    set δ := min (k - 6) 1 with hδ
    have δ0 : 0 < δ := lt_min (by linarith) one_pos
    have δ1 : δ ≤ 1 := min_le_right _ _
    have δk : 6 + δ ≤ k := by have := min_le_left (k - 6) 1; linarith
    set ε := Real.sqrt (δ / 200) with hε
    have ε2 : ε ^ 2 = δ / 200 := Real.sq_sqrt (by positivity)
    have ε0 : 0 ≤ ε := Real.sqrt_nonneg _
    have εh : ε < 1 / 2 := by nlinarith
    set x := 1 / 2 - ε with hx
    set y := 1 / 2 + ε with hy
    have x0 : 0 < x := by rw [hx]; linarith
    have y0 : 0 < y := by rw [hy]; linarith
    clear_value x y ε
    have hpar := (RegGen_parity_ge.{u} M (x ^ 2) (x * y) (y ^ 2) (by positivity) (by positivity)
      (by positivity) (by rw [hx, hy]; ring)).2.2.1
    have r1 : x ^ 2 / (x * y + x ^ 2) = x := by
      rw [div_eq_iff (by positivity)]; rw [hx, hy]; ring
    have r2 : y ^ 2 / (x * y + y ^ 2) = y := by
      rw [div_eq_iff (by positivity)]; rw [hx, hy]; ring
    rw [r1, r2] at hpar
    have k0 : k ≠ 0 := by linarith
    have Mxx : M x x = x := R01Exp.expmean_diag k x k0
    have Myy : M y y = y := R01Exp.expmean_diag k y k0
    have Myx : M y x = M x y := by simp only [hM]; rw [add_comm (Real.exp (k * y))]
    rw [Mxx, Myy, Myx] at hpar
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hpar
    -- lower bound on M x y
    set k' := 6 + δ with hk'
    have hk'0 : 0 < k' := by rw [hk']; linarith
    have hmono := R01Exp.expmean_mono hk'0 δk x y
    rw [R01Exp.expmean_eq k' x y hk'0.ne'] at hmono
    have hxy2 : k' * (x - y) / 2 = -(k' * ε) := by rw [hx, hy]; ring
    rw [hxy2, Real.cosh_neg] at hmono
    have hlc := R01Exp.logcosh_ge (k' * ε)
    set G := k' * δ / (400 + k' ^ 2 * δ) with hG
    have hG0 : 0 ≤ G := by positivity
    have hGe : G = (k' * ε) ^ 2 / (2 + (k' * ε) ^ 2) / k' := by
      rw [hG, mul_pow, ε2]; field_simp; ring
    have hMG : 1 / 2 + G ≤ M x y := by
      have : (k' * ε) ^ 2 / (2 + (k' * ε) ^ 2) / k' ≤ Real.log (Real.cosh (k' * ε)) / k' :=
        div_le_div_of_nonneg_right hlc hk'0.le
      have hs : (x + y) / 2 = 1 / 2 := by rw [hx, hy]; ring
      simp only [hM]; rw [hs] at hmono; linarith
    have hsq : (1 / 2 + G) ^ 2 ≤ M x y ^ 2 := pow_le_pow_left₀ (by positivity) hMG 2
    have h1x : 1 - x = y := by rw [hx, hy]; ring
    have h1y : 1 - y = x := by rw [hx, hy]; ring
    rw [h1x, h1y]
    have hP : x * y = 1 / 4 - δ / 200 := by rw [hx, hy, ← ε2]; ring
    have hF : 1 / 4 < 2 * (x * y) ^ 2 + 2 * (x * y) * (1 / 2 + G) ^ 2 := by
      rw [hP, hG, hk']; exact R01Exp.F_pos δ0 δ1
    have hxy0 : 0 ≤ x * y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hxy0]
  rcases lt_or_gt_of_ne (show k ≠ 0 by intro h; rw [h] at hk; norm_num at hk) with hneg | hpos'
  · have hk' : 6 < -k := by rw [abs_of_neg hneg] at hk; exact hk
    have h := pos (-k) hk'
    have h2 := (Reg_relabel_eq.{u} (fun x₁ x₂ => Real.log ((Real.exp (-k * x₁) + Real.exp (-k * x₂)) / 2) / (-k))
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) (fun I hI => hI) (fun I hI => by
        show 1 - I.θ₂ = 0 ∧ 1 - I.θ₁ = 1
        rw [hI.1, hI.2]; norm_num)).2
    have hf : (fun x₁ x₂ : ℝ => 1 - Real.log ((Real.exp (-k * (1 - x₁)) + Real.exp (-k * (1 - x₂))) / 2) / (-k))
        = fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k := by
      funext x₁ x₂
      have := R01Exp.expmean_neg (-k) x₁ x₂ (by linarith)
      simp only [neg_neg] at this
      exact this
    rw [hf] at h2
    rw [h2]; exact h
  · exact pos k (by rw [abs_of_pos hpos'] at hk; exact hk)

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

/-- **Exact window for exponential means over known-`{0,1}` structures**: for `k ≠ 0`,
`Reg_{0,1}(M_k) = 1/4 ↔ |k| ≤ 6`. -/
theorem Reg01_exp_mean_iff_aux (k : ℝ) (hk0 : k ≠ 0) :
    Reg.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k)
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ |k| ≤ 6 := by
  constructor
  · intro h
    by_contra hc
    have := Reg01_exp_mean_gt.{u} k (lt_of_not_ge hc)
    rw [h] at this; exact lt_irrefl _ this
  · intro h
    refine le_antisymm ((reg01_le_gen.{u} _).trans (RegGen_exp_mean.{u} k hk0 h).le) ?_
    refine le_trans ?_ (RegGen_ge_diag.{u} _ (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rw [EReal.coe_le_coe_iff, R01Exp.expmean_diag k (1 / 2) hk0]
    norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (k : ℝ) (hk0 : k ≠ 0) :
    Reg.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k)
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ |k| ≤ 6 :=
  Reg01_exp_mean_iff_aux.{u} k hk0
