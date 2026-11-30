-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_eq8_asymptotics_eq9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:20:37.100476+00:00
-- url     : https://prove2.me/submissions/4516e27e-345a-49e1-870e-876ec9d6a9ab

import Mathlib

open Filter Asymptotics in
theorem solution (K : ℕ) (hK : 2 ≤ K) (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) :
    let N : ℕ → ℕ := fun m => ⌈4 / θ ^ 2 * Real.log (m / Real.log K)⌉₊
    let F : ℕ → ℝ := fun m => 2 * Real.exp (-(N m * θ ^ 2 / 8)) +
      Real.sqrt (Real.log (N m * (N m + 1) ^ 2 * (K : ℝ) ^ N m / δ) / (2 * m)) -
      Real.sqrt (2 * Real.log m * Real.log K / (m * θ ^ 2))
    F =O[atTop] (fun m : ℕ => 1 / Real.sqrt m) ∧
    F =o[atTop] (fun m : ℕ => Real.sqrt (Real.log m / m)) := by
  intro N F
  set L := Real.log K with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  set c : ℝ := 4 / θ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set c' : ℝ := c + c * |Real.log L| + 2 with hc'
  have hc'0 : 0 < c' := by positivity
  set C2 : ℝ := 6 * Real.sqrt c' + (1 + c * |Real.log L|) * L + |Real.log δ| with hC2
  have hC20 : 0 ≤ C2 := by positivity
  have hκ : 0 < Real.sqrt (c * L / 2) := Real.sqrt_pos.2 (by positivity)
  set C : ℝ := 2 * Real.sqrt L + C2 / (2 * Real.sqrt (c * L / 2)) with hC
  -- |√X - √A| ≤ |X - A| / √A
  have sqlem : ∀ X A : ℝ, 0 < A → |Real.sqrt X - Real.sqrt A| ≤ |X - A| / Real.sqrt A := by
    intro X A hA
    have hsA := Real.sqrt_pos.2 hA
    rw [le_div_iff₀ hsA]
    rcases le_or_gt X 0 with hX | hX
    · rw [Real.sqrt_eq_zero'.2 hX, zero_sub, abs_neg, abs_of_pos hsA, Real.mul_self_sqrt hA.le,
        abs_of_nonpos (by linarith)]
      linarith
    · have hsX := Real.sqrt_pos.2 hX
      have e : X - A = (Real.sqrt X - Real.sqrt A) * (Real.sqrt X + Real.sqrt A) := by
        rw [show (Real.sqrt X - Real.sqrt A) * (Real.sqrt X + Real.sqrt A) =
          Real.sqrt X * Real.sqrt X - Real.sqrt A * Real.sqrt A by ring,
          Real.mul_self_sqrt hX.le, Real.mul_self_sqrt hA.le]
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt X + Real.sqrt A)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  -- pointwise bound
  have hpt : ∀ m : ℕ, max 3 (⌈L⌉₊ + 1) ≤ m → |F m| ≤ C * (1 / Real.sqrt m) := by
    intro m hm
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
    have hmL : L < m := by
      have h1 : (⌈L⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
      linarith [Nat.le_ceil L]
    have hm0 : (0 : ℝ) < m := by linarith
    set t := Real.log m with ht
    have ht1 : 1 ≤ t := by
      rw [ht, ← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hlogmL : Real.log (m / L) = t - Real.log L := Real.log_div hm0.ne' hL0.ne'
    have hpos : 0 < Real.log (m / L) := Real.log_pos ((one_lt_div hL0).2 hmL)
    have hN1 : 1 ≤ N m := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1
      (Nat.ceil_pos.2 (by positivity)))
    have hNlo : c * Real.log (m / L) ≤ N m := Nat.le_ceil _
    have hNhi : (N m : ℝ) < c * Real.log (m / L) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN1R : (1 : ℝ) ≤ N m := by exact_mod_cast hN1
    have habsl := le_abs_self (Real.log L)
    have habsl' := neg_abs_le (Real.log L)
    have hNct : |(N m : ℝ) - c * t| ≤ 1 + c * |Real.log L| := by
      rw [hlogmL] at hNlo hNhi
      rw [abs_le]; constructor <;> nlinarith
    -- term 1
    have hT1 : Real.exp (-(N m * θ ^ 2 / 8)) ≤ Real.sqrt L / Real.sqrt m := by
      rw [← Real.sqrt_div hL0.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hL0 hm0)]
      apply Real.exp_le_exp.2
      have h1 : Real.log (L / m) = -Real.log (m / L) := by rw [← Real.log_inv, inv_div]
      rw [h1]
      have := mul_le_mul_of_nonneg_left hNlo (show 0 ≤ θ ^ 2 / 8 by positivity)
      have e : θ ^ 2 / 8 * (c * Real.log (m / L)) = Real.log (m / L) / 2 := by
        rw [hc]; field_simp; ring
      rw [e] at this
      nlinarith
    -- the logarithm
    have hNpos : (0 : ℝ) < N m := by linarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hlog : Real.log (N m * (N m + 1) ^ 2 * (K : ℝ) ^ N m / δ) =
        Real.log (N m) + 2 * Real.log (N m + 1) + N m * L - Real.log δ := by
      rw [Real.log_div (by positivity) hδ.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlogle : ∀ x : ℝ, 0 ≤ x → Real.log x ≤ 2 * Real.sqrt x := by
      intro x hx
      have := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.sqrt_eq_rpow]; linarith
    have hl1 : 0 ≤ Real.log (N m) := Real.log_nonneg hN1R
    have hl2 : Real.log (N m) ≤ Real.log (N m + 1) := Real.log_le_log hNpos (by linarith)
    have hl3 : Real.log (N m + 1) ≤ 2 * Real.sqrt (N m + 1) := hlogle _ (by linarith)
    have hN1c : (N m : ℝ) + 1 ≤ c' * t := by
      rw [hlogmL] at hNhi
      rw [hc']
      have : 0 ≤ c * |Real.log L| + 2 := by positivity
      nlinarith
    have hsq1 : Real.sqrt (N m + 1) ≤ Real.sqrt c' * Real.sqrt t := by
      rw [← Real.sqrt_mul hc'0.le]; exact Real.sqrt_le_sqrt hN1c
    have hst1 : 1 ≤ Real.sqrt t := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht1
    set D := Real.log (N m) + 2 * Real.log (N m + 1) + ((N m : ℝ) - c * t) * L - Real.log δ with hD
    have hDle : |D| ≤ C2 * Real.sqrt t := by
      have h1 : |((N m : ℝ) - c * t) * L| ≤ (1 + c * |Real.log L|) * L := by
        rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_right hNct hL0.le
      have h2 : |D| ≤ Real.log (N m) + 2 * Real.log (N m + 1) + (1 + c * |Real.log L|) * L +
          |Real.log δ| := by
        rw [hD]
        calc _ ≤ |Real.log (N m) + 2 * Real.log (N m + 1)| + |((N m : ℝ) - c * t) * L| +
              |Real.log δ| := by
              refine (abs_sub _ _).trans ?_
              gcongr
              exact abs_add_le _ _
          _ ≤ _ := by
              rw [abs_of_nonneg (by linarith)]
              gcongr
      have h3 : 0 ≤ (1 + c * |Real.log L|) * L + |Real.log δ| := by positivity
      have h5 : Real.log (N m) + 2 * Real.log (N m + 1) ≤ 6 * (Real.sqrt c' * Real.sqrt t) := by
        linarith
      have h6 := mul_le_mul_of_nonneg_left hst1 h3
      calc |D| ≤ 6 * (Real.sqrt c' * Real.sqrt t) +
            ((1 + c * |Real.log L|) * L + |Real.log δ|) * Real.sqrt t := by linarith
        _ = C2 * Real.sqrt t := by rw [hC2]; ring
    -- X - A
    set X := Real.log (N m * (N m + 1) ^ 2 * (K : ℝ) ^ N m / δ) / (2 * m) with hX
    set A := 2 * t * L / (m * θ ^ 2) with hA
    have hA0 : 0 < A := by
      rw [hA]; have : 0 < t := by linarith
      positivity
    have hXA : X - A = D / (2 * m) := by
      rw [hX, hA, hlog, hD, hc]; field_simp; ring
    have hsA : Real.sqrt A = Real.sqrt (c * L / 2) * Real.sqrt t / Real.sqrt m := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
      congr 1; rw [hA, hc]; field_simp; ring
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
    have hsmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
    have hst0 : 0 < Real.sqrt t := by linarith
    have hdiff : |Real.sqrt X - Real.sqrt A| ≤ C2 / (2 * Real.sqrt (c * L / 2)) * (1 / Real.sqrt m) := by
      refine (sqlem X A hA0).trans ?_
      rw [hXA, hsA, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m)]
      rw [div_le_iff₀ (by positivity)]
      calc |D| / (2 * m) ≤ C2 * Real.sqrt t / (2 * m) := by gcongr
        _ = C2 / (2 * Real.sqrt (c * L / 2)) * (1 / Real.sqrt m) *
              (Real.sqrt (c * L / 2) * Real.sqrt t / Real.sqrt m) := by
            field_simp
            rw [Real.sq_sqrt hm0.le]
    have hF : F m = 2 * Real.exp (-(N m * θ ^ 2 / 8)) + (Real.sqrt X - Real.sqrt A) := by
      change 2 * Real.exp (-(N m * θ ^ 2 / 8)) + Real.sqrt X - Real.sqrt A = _
      ring
    rw [hF]
    calc |2 * Real.exp (-(N m * θ ^ 2 / 8)) + (Real.sqrt X - Real.sqrt A)|
        ≤ |2 * Real.exp (-(N m * θ ^ 2 / 8))| + |Real.sqrt X - Real.sqrt A| := abs_add_le _ _
      _ ≤ 2 * (Real.sqrt L / Real.sqrt m) + C2 / (2 * Real.sqrt (c * L / 2)) * (1 / Real.sqrt m) := by
          rw [abs_of_pos (by positivity)]
          gcongr
      _ = C * (1 / Real.sqrt m) := by rw [hC]; ring
  have hO : F =O[atTop] (fun m : ℕ => 1 / Real.sqrt m) := by
    refine IsBigO.of_bound C (eventually_atTop.2 ⟨max 3 (⌈L⌉₊ + 1), fun m hm => ?_⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt m)]
    exact hpt m hm
  refine ⟨hO, hO.trans_isLittleO ?_⟩
  rw [isLittleO_iff]
  intro ε hε
  refine eventually_atTop.2 ⟨⌈Real.exp (1 / ε ^ 2)⌉₊ + 1, fun m hm => ?_⟩
  have hmR : Real.exp (1 / ε ^ 2) < m := by
    have : (⌈Real.exp (1 / ε ^ 2)⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    linarith [Nat.le_ceil (Real.exp (1 / ε ^ 2))]
  have hm0 : (0 : ℝ) < m := lt_trans (Real.exp_pos _) hmR
  have hlog : 1 / ε ^ 2 < Real.log m := by
    rw [← Real.log_exp (1 / ε ^ 2)]; exact Real.log_lt_log (Real.exp_pos _) hmR
  have hlog0 : 0 < Real.log m := lt_trans (by positivity) hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hlog0.le]
  have hsl : 1 ≤ ε * Real.sqrt (Real.log m) := by
    have h1 : Real.sqrt (1 / ε ^ 2) = 1 / ε := by
      rw [Real.sqrt_div' 1 (sq_nonneg ε), Real.sqrt_one, Real.sqrt_sq hε.le]
    have h2 : Real.sqrt (1 / ε ^ 2) ≤ Real.sqrt (Real.log m) := Real.sqrt_le_sqrt hlog.le
    rw [h1] at h2
    rw [div_le_iff₀ hε] at h2
    linarith
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  rw [div_le_iff₀ hsm]
  calc 1 ≤ ε * Real.sqrt (Real.log m) := hsl
    _ = ε * (Real.sqrt (Real.log m) / Real.sqrt m) * Real.sqrt m := by field_simp
