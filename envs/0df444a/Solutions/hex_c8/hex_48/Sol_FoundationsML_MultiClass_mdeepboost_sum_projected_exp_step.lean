-- Prove2me | solution 1 for FoundationsML.MultiClass.mdeepboost_sum_projected_exp_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:56.000172+00:00
-- url     : https://prove2.me/submissions/a13e2f67-0253-4513-9355-4c5483d8604b

import Mathlib

open Finset in
theorem solution {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (α : Fin N → ℝ) (k : Fin N) (hm : 0 < m)
    (hpm : ∀ i, ∀ l ∈ univ.erase (y i), h k (x i) (y i) - h k (x i) l = 1 ∨
      h k (x i) (y i) - h k (x i) l = -1) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l)) + ∑ j, Λ j * α j
    let S : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l)
    let D : Fin m → L → ℝ := fun i l => Real.exp (1 - g α i l) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, ∑ l ∈ univ.erase (y i), D i l * (h k (x i) (y i) - h k (x i) l))
    0 < ε → ε < 1 →
    let ηt : ℝ := if (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) < Λ k * m / S then -α k
      else Real.log (-(Λ k * m / (2 * ε * S)) + Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε))
    (-α k ≤ ηt ∧
      ∀ η' : ℝ, -α k ≤ η' → Fsum (α + ηt • Pi.single k 1) ≤ Fsum (α + η' • Pi.single k 1)) := by
  intro g Fsum S D ε hε0 hε1 ηt
  set d : Fin m → L → ℝ := fun i l => h k (x i) (y i) - h k (x i) l with hd
  -- g along the coordinate direction
  have hgline : ∀ (η : ℝ) i l, g (α + η • Pi.single k 1) i l = g α i l + η * d i l := by
    intro η i l
    simp only [g, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hlinline : ∀ η : ℝ, ∑ j, Λ j * (α + η • Pi.single k 1 : Fin N → ℝ) j = ∑ j, Λ j * α j + Λ k * η := by
    intro η
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hline : ∀ η : ℝ, Fsum (α + η • Pi.single k 1) = (1 / m) * (∑ i, ∑ l ∈ univ.erase (y i),
      Real.exp (1 - g α i l - η * d i l)) + (∑ j, Λ j * α j + Λ k * η) := by
    intro η
    simp only [Fsum]
    rw [hlinline]
    congr 2
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l _
    rw [hgline]; ring_nf
  -- split the weighted sums according to the sign of d
  set P : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), if d i l = 1 then Real.exp (1 - g α i l) else 0
  set Q : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), if d i l = 1 then 0 else Real.exp (1 - g α i l)
  have hSPQ : S = P + Q := by
    simp only [S, P, Q, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l _; split_ifs <;> ring
  have hdsum : ∑ i, ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l) * d i l = P - Q := by
    simp only [P, Q, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l hl
    rcases hpm i l hl with h1 | h1
    · simp only [d] at h1 ⊢; norm_num [h1]
    · simp only [d] at h1 ⊢; norm_num [h1]
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => sum_nonneg fun l _ => by
    split_ifs <;> positivity
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sum_nonneg fun l _ => by
    split_ifs <;> positivity
  have hεPQ : ε * S = Q := by
    have hS0 : S ≠ 0 := by
      apply ne_of_gt
      simp only [S]
      apply sum_pos (fun i _ => sum_pos (fun l _ => Real.exp_pos _) univ_nontrivial.erase_nonempty)
      exact ⟨⟨0, hm⟩, mem_univ _⟩
    simp only [ε, D]
    have : ∑ i, ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l) / S * d i l = (P - Q) / S := by
      rw [← hdsum, sum_div]; apply sum_congr rfl; intro i _; rw [sum_div]
      apply sum_congr rfl; intro l _; ring
    rw [this]; field_simp; rw [hSPQ]; ring
  have hS0 : 0 < S := by
    simp only [S]
    apply sum_pos (fun i _ => sum_pos (fun l _ => Real.exp_pos _) univ_nontrivial.erase_nonempty)
    exact ⟨⟨0, hm⟩, mem_univ _⟩
  have hQpos : 0 < Q := by rw [← hεPQ]; exact mul_pos hε0 hS0
  have hPpos : 0 < P := by
    have : (1 - ε) * S = P := by linarith [hSPQ]
    rw [← this]; apply mul_pos <;> linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the line function
  have hexpline : ∀ t : ℝ, Fsum (α + t • Pi.single k 1) =
      (1 / m) * (P * Real.exp (-t) + Q * Real.exp t) + (∑ j, Λ j * α j + Λ k * t) := by
    intro t
    rw [hline]
    congr 2
    simp only [P, Q, mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro l hl
    rcases hpm i l hl with h1 | h1
    · have h1' : d i l = 1 := h1
      simp only [h1', if_true, sub_eq_add_neg, Real.exp_add]; ring
    · have h1' : d i l = -1 := h1
      have hne1 : ¬ ((-1 : ℝ) = 1) := by norm_num
      simp only [h1', hne1, if_false, sub_eq_add_neg, Real.exp_add]; ring_nf
  -- tangent inequality for t ↦ P e^{-t} + Q e^{t}
  have htan : ∀ t0 t : ℝ, P * Real.exp (-t0) + Q * Real.exp t0 +
      (t - t0) * (-P * Real.exp (-t0) + Q * Real.exp t0) ≤ P * Real.exp (-t) + Q * Real.exp t := by
    intro t0 t
    have e1 : Real.exp (-t) ≥ Real.exp (-t0) * (1 - (t - t0)) := by
      have : Real.exp (-t) = Real.exp (-t0) * Real.exp (-(t - t0)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t - t0))])
        (Real.exp_pos _).le
    have e2 : Real.exp t ≥ Real.exp t0 * (1 + (t - t0)) := by
      have : Real.exp t = Real.exp t0 * Real.exp (t - t0) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t - t0)])
        (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left e1 hPpos.le
    have h2 := mul_le_mul_of_nonneg_left e2 hQpos.le
    nlinarith
  -- comparison of line values from the tangent inequality
  have hcmp : ∀ t0 t : ℝ, 0 ≤ (t - t0) * (-P * Real.exp (-t0) + Q * Real.exp t0 + Λ k * m) →
      Fsum (α + t0 • Pi.single k 1) ≤ Fsum (α + t • Pi.single k 1) := by
    intro t0 t hnn
    rw [hexpline, hexpline]
    have := htan t0 t
    have key : P * Real.exp (-t0) + Q * Real.exp t0 + Λ k * m * t0 ≤
        P * Real.exp (-t) + Q * Real.exp t + Λ k * m * t := by nlinarith
    have h2 : (1 / (m : ℝ)) * (P * Real.exp (-t0) + Q * Real.exp t0 + Λ k * m * t0) ≤
        (1 / (m : ℝ)) * (P * Real.exp (-t) + Q * Real.exp t + Λ k * m * t) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have h3 : ∀ s : ℝ, (1 / (m : ℝ)) * (P * Real.exp (-s) + Q * Real.exp s + Λ k * m * s) =
        (1 / (m : ℝ)) * (P * Real.exp (-s) + Q * Real.exp s) + Λ k * s := by
      intro s; field_simp
    rw [h3, h3] at h2; linarith
  have hPS : P = (1 - ε) * S := by linarith [hSPQ]
  -- derivative sign at the boundary
  set D0 : ℝ := -P * Real.exp (-(-α k)) + Q * Real.exp (-α k) + Λ k * m with hD0
  have hcond : (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) < Λ k * m / S ↔ 0 < D0 := by
    rw [hD0, neg_neg, hPS, ← hεPQ, lt_div_iff₀ hS0]
    constructor <;> intro hh <;> nlinarith
  by_cases hc : (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) < Λ k * m / S
  · have hηt : ηt = -α k := if_pos hc
    rw [hηt]
    refine ⟨le_rfl, fun η' hη' => hcmp _ _ ?_⟩
    have := hcond.1 hc
    exact mul_nonneg (by linarith) this.le
  · have hηt : ηt = Real.log (-(Λ k * m / (2 * ε * S)) +
        Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε)) := if_neg hc
    have hD0le : D0 ≤ 0 := by
      by_contra hpos; push Not at hpos; exact hc (hcond.2 hpos)
    set A : ℝ := Λ k * m / (2 * ε * S) with hA
    have hA' : A = Λ k * m / (2 * Q) := by rw [hA, ← hεPQ]; ring
    have hPQ : (1 - ε) / ε = P / Q := by
      rw [← hεPQ]; field_simp; linarith [hSPQ]
    set r : ℝ := Real.sqrt (A ^ 2 + (1 - ε) / ε) with hr
    have hr2 : r ^ 2 = A ^ 2 + P / Q := by
      rw [hr, Real.sq_sqrt (by rw [hPQ]; positivity), hPQ]
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hu : 0 < -A + r := by
      have hgt : A ^ 2 < r ^ 2 := by rw [hr2]; have : 0 < P / Q := by positivity
                                     linarith
      nlinarith [abs_lt_of_sq_lt_sq' hgt hr0 |>.2, sq_nonneg (A - r)]
    set η : ℝ := Real.log (-A + r) with hηdef
    have hη : Real.exp η = -A + r := Real.exp_log hu
    have hquad : Q * Real.exp η ^ 2 + Λ k * m * Real.exp η - P = 0 := by
      rw [hη]
      have hΛ : Λ k * m = 2 * Q * A := by rw [hA']; field_simp
      rw [hΛ]
      have : Q * r ^ 2 = Q * A ^ 2 + P := by rw [hr2]; field_simp
      linear_combination this
    have hEη : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hfoc : -P * Real.exp (-η) + Q * Real.exp η + Λ k * m = 0 := by
      have hpos := Real.exp_pos η
      have : (-P * Real.exp (-η) + Q * Real.exp η + Λ k * m) * Real.exp η = 0 := by
        have : -P * (Real.exp (-η) * Real.exp η) + Q * Real.exp η ^ 2 + Λ k * m * Real.exp η = 0 := by
          rw [hEη]; linarith [hquad]
        linarith [this]
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hpos.ne'
    rw [hηt]
    have hge : -α k ≤ η := by
      by_contra hlt; push Not at hlt
      have h1 : Real.exp η < Real.exp (-α k) := Real.exp_lt_exp.2 hlt
      have h2 : Real.exp (-(-α k)) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
      have := mul_lt_mul_of_pos_left h1 hQpos
      have := mul_lt_mul_of_pos_left h2 hPpos
      linarith
    refine ⟨hge, fun η' _ => hcmp _ _ ?_⟩
    rw [hfoc, mul_zero]
