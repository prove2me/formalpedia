-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_gt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:10:30.421023+00:00
-- url     : https://prove2.me/submissions/c4d64374-df56-447c-98a3-dd7a734e2a6f

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge

universe u

namespace PriorAgnosticAgg

namespace PMSharp

lemma diag (p : ℝ) (hp : p ≠ 0) {y : ℝ} (hy : 0 ≤ y) : ((y ^ p + y ^ p) / 2) ^ (1 / p) = y := by
  have : (y ^ p + y ^ p) / 2 = y ^ p := by ring
  rw [this, ← Real.rpow_mul hy, mul_one_div_cancel hp, Real.rpow_one]

/-- `r ≤ M_p(x, y)` for every `p ≥ k`, from `r^k ≤ (x^k + y^k)/2` (convexity of `t ↦ t^{p/k}`). -/
lemma lower (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : (k : ℝ) ≤ p) {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (h : r ^ k ≤ (x ^ k + y ^ k) / 2) :
    r ≤ ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : 0 < p := lt_of_lt_of_le hk0 hp
  have hq : 1 ≤ p / k := by rw [le_div_iff₀ hk0]; linarith
  have hxk : 0 ≤ x ^ k := pow_nonneg hx k
  have hyk : 0 ≤ y ^ k := pow_nonneg hy k
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.2 hxk) (Set.mem_Ici.2 hyk)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have epow : ∀ z : ℝ, 0 ≤ z → (z ^ k) ^ (p / k) = z ^ p := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, mul_div_cancel₀ _ hk0.ne']
  rw [epow x hx, epow y hy] at hconv
  have hA : ((x ^ k + y ^ k) / 2) ^ (p / k) ≤ (x ^ p + y ^ p) / 2 := by
    have e : (x ^ k + y ^ k) / 2 = 1 / 2 * x ^ k + 1 / 2 * y ^ k := by ring
    rw [e]; linarith
  have hrp : r ^ p ≤ (x ^ p + y ^ p) / 2 := by
    calc r ^ p = (r ^ k) ^ (p / k) := (epow r hr).symm
      _ ≤ ((x ^ k + y ^ k) / 2) ^ (p / k) :=
          Real.rpow_le_rpow (pow_nonneg hr k) h (by positivity)
      _ ≤ _ := hA
  have := Real.rpow_le_rpow (Real.rpow_nonneg hr p) hrp (by positivity : (0:ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul hr, mul_one_div_cancel hp0.ne', Real.rpow_one] at this

/-- `M_p(x, y) ≤ r` for every `p ≤ -k`, from `(1/r)^k ≤ ((1/x)^k + (1/y)^k)/2`. -/
lemma upper (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : p ≤ -(k : ℝ)) {x y r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (h : r⁻¹ ^ k ≤ (x⁻¹ ^ k + y⁻¹ ^ k) / 2) :
    ((x ^ p + y ^ p) / 2) ^ (1 / p) ≤ r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set q := -p with hqdef
  have hq0 : 0 < q := by linarith
  have hkq : (k : ℝ) ≤ q := by linarith
  have ep : ∀ z : ℝ, 0 < z → z ^ p = z⁻¹ ^ q := by
    intro z hz
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, hqdef, neg_neg]
  rw [ep x hx, ep y hy]
  have hlow := lower k hk q hkq (inv_nonneg.2 hx.le) (inv_nonneg.2 hy.le) (inv_nonneg.2 hr.le) h
  set A := (x⁻¹ ^ q + y⁻¹ ^ q) / 2 with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; have := Real.rpow_nonneg (inv_nonneg.2 hx.le) q
    have := Real.rpow_nonneg (inv_nonneg.2 hy.le) q; positivity
  have e : 1 / p = -(1 / q) := by rw [hqdef]; ring
  rw [e, Real.rpow_neg hA0]
  have hpos : 0 < A ^ (1 / q) := lt_of_lt_of_le (inv_pos.2 hr) hlow
  rw [inv_le_comm₀ hpos hr]
  exact hlow

end PMSharp

/-- **Power means outside `[-2, 4]` lose on general structures** (explicit witnesses for `p ≥ 5` and
`p ≤ -3`). -/
theorem RegGen_power_mean_gt_aux (p : ℝ) (hp : 5 ≤ p ∨ p ≤ -3) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) := by
  rcases hp with hp | hp
  · have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
    have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
      (21/55) (14/55) (6/55) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    have e1 : (21/55 : ℝ) / (14/55 + 21/55) = 3/5 := by norm_num
    have e2 : (6/55 : ℝ) / (14/55 + 6/55) = 3/10 := by norm_num
    rw [e1, e2, PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 3/5),
      PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 3/10)] at h
    have hL := PMSharp.lower 5 (by norm_num) p (by exact_mod_cast hp) (x := 3/5) (y := 3/10)
      (r := 13/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hL' := PMSharp.lower 5 (by norm_num) p (by exact_mod_cast hp) (x := 3/10) (y := 3/5)
      (r := 13/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have s1 : (13/25 : ℝ) ^ 2 ≤ ((((3/5 : ℝ) ^ p + (3/10) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hL 2
    have s2 : (13/25 : ℝ) ^ 2 ≤ ((((3/10 : ℝ) ^ p + (3/5) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hL' 2
    nlinarith [s1, s2]
  · have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
    have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p))
      (4/9) (2/9) (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    have e1 : (2/9 : ℝ) / (4/9 + 2/9) = 1/3 := by norm_num
    have e2 : (2/9 : ℝ) / (1/9 + 2/9) = 2/3 := by norm_num
    rw [e1, e2, PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 1/3),
      PMSharp.diag p hp0 (by norm_num : (0:ℝ) ≤ 2/3)] at h
    have hU := PMSharp.upper 3 (by norm_num) p (by exact_mod_cast hp) (x := 1/3) (y := 2/3)
      (r := 41/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU' := PMSharp.upper 3 (by norm_num) p (by exact_mod_cast hp) (x := 2/3) (y := 1/3)
      (r := 41/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have s1 : (59/100 : ℝ) ^ 2 ≤ (1 - (((1/3 : ℝ) ^ p + (2/3) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have s2 : (59/100 : ℝ) ^ 2 ≤ (1 - (((2/3 : ℝ) ^ p + (1/3) ^ p) / 2) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [s1, s2]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : 5 ≤ p ∨ p ≤ -3) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) :=
  RegGen_power_mean_gt_aux.{u} p hp
