-- Prove2me | solution 1 for PlugInRisk.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:06:27.493561+00:00
-- url     : https://prove2.me/submissions/ae80b320-5305-488b-a788-dc441c5597b5

import Mathlib

theorem solution (a b : ℝ) (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      Summable (fun n : ℕ => (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) *
        min (x * (2 : ℝ) ^ ((n : ℝ) + 1)) ((2 : ℝ) ^ (b * ((n : ℝ) + 1)))) ∧
      ∑' n : ℕ, (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) *
        min (x * (2 : ℝ) ^ ((n : ℝ) + 1)) ((2 : ℝ) ^ (b * ((n : ℝ) + 1)))
        ≤ C * max (x ^ ((a - b) / (1 - b))) x := by
  let r₁ : ℝ := (2 : ℝ) ^ (1 - a)
  let r₂ : ℝ := (2 : ℝ) ^ (b - a)
  have hr₁_gt : 1 < r₁ := Real.one_lt_rpow one_lt_two (by linarith)
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos two_pos _
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C : ℝ := r₁ / (r₁ - 1) + 1 / (1 - r₂)
  have hCpos : 0 < C := by
    dsimp [C]
    have h1 : 0 < r₁ - 1 := sub_pos.mpr hr₁_gt
    have h2 : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt
    positivity
  refine ⟨C, hCpos, fun x hx => ?_⟩
  let f : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) *
    min (x * (2 : ℝ) ^ ((n : ℝ) + 1)) ((2 : ℝ) ^ (b * ((n : ℝ) + 1)))
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => by
    dsimp [f]
    exact mul_nonneg (Real.rpow_nonneg two_pos.le _)
      (le_min (mul_nonneg hx (Real.rpow_nonneg two_pos.le _)) (Real.rpow_nonneg two_pos.le _))
  have hf_le_r2 : ∀ n : ℕ, f n ≤ r₂ ^ (n + 1) := fun n => by
    dsimp [f, r₂]
    calc (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) *
          min (x * (2 : ℝ) ^ ((n : ℝ) + 1)) ((2 : ℝ) ^ (b * ((n : ℝ) + 1)))
        ≤ (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) * (2 : ℝ) ^ (b * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg two_pos.le _)
      _ = (2 : ℝ) ^ (-(a * ((n : ℝ) + 1)) + b * ((n : ℝ) + 1)) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ ((b - a) * ((n + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
      _ = ((2 : ℝ) ^ (b - a)) ^ (n + 1) := by
          rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have hf_le_r1 : ∀ n : ℕ, f n ≤ x * r₁ ^ (n + 1) := fun n => by
    dsimp [f, r₁]
    calc (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) *
          min (x * (2 : ℝ) ^ ((n : ℝ) + 1)) ((2 : ℝ) ^ (b * ((n : ℝ) + 1)))
        ≤ (2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) * (x * (2 : ℝ) ^ ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg two_pos.le _)
      _ = x * ((2 : ℝ) ^ (-(a * ((n : ℝ) + 1))) * (2 : ℝ) ^ ((n : ℝ) + 1)) := by ring
      _ = x * (2 : ℝ) ^ (-(a * ((n : ℝ) + 1)) + ((n : ℝ) + 1)) := by
          rw [← Real.rpow_add two_pos]
      _ = x * (2 : ℝ) ^ ((1 - a) * ((n + 1 : ℕ) : ℝ)) := by congr 2; push_cast; ring
      _ = x * ((2 : ℝ) ^ (1 - a)) ^ (n + 1) := by
          rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have hf_sum : Summable f := by
    have hgeom : Summable (fun n : ℕ => r₂ * r₂ ^ n) :=
      (summable_geometric_of_lt_one hr₂_pos.le hr₂_lt).mul_left r₂
    refine Summable.of_nonneg_of_le hf_nn (fun n => ?_) hgeom
    simpa [pow_succ', mul_comm] using hf_le_r2 n
  refine ⟨hf_sum, ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hzero : ∀ n : ℕ, f n = 0 := fun n => by
      dsimp [f]
      have hpos : 0 ≤ (2 : ℝ) ^ (b * ((n : ℝ) + 1)) := Real.rpow_nonneg two_pos.le _
      simp [min_eq_left hpos]
    have htsum0 : ∑' n : ℕ, f n = 0 := by simp [hzero]
    change ∑' n : ℕ, f n ≤ _
    rw [htsum0]
    exact mul_nonneg hCpos.le (le_max_right _ _)
  · by_cases hx1 : 1 ≤ x
    · have hgeom : Summable (fun n : ℕ => r₂ * r₂ ^ n) :=
        (summable_geometric_of_lt_one hr₂_pos.le hr₂_lt).mul_left r₂
      have hle_tail : ∑' n : ℕ, f n ≤ ∑' n : ℕ, r₂ * r₂ ^ n :=
        hf_sum.tsum_le_tsum (fun n => by simpa [pow_succ', mul_comm] using hf_le_r2 n) hgeom
      have heval : ∑' n : ℕ, r₂ * r₂ ^ n = r₂ / (1 - r₂) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr₂_pos.le hr₂_lt]
        ring
      have hr2_le : r₂ / (1 - r₂) ≤ C := by
        have h1 : r₂ / (1 - r₂) ≤ 1 / (1 - r₂) :=
          div_le_div_of_nonneg_right hr₂_lt.le (sub_pos.mpr hr₂_lt).le
        have h2 : 0 ≤ r₁ / (r₁ - 1) := div_nonneg (by linarith) (sub_pos.mpr hr₁_gt).le
        dsimp [C]
        linarith
      calc ∑' n : ℕ, f n
          ≤ C := hle_tail.trans (heval.le.trans hr2_le)
        _ ≤ C * x := le_mul_of_one_le_right hCpos.le hx1
        _ ≤ C * max (x ^ ((a - b) / (1 - b))) x :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hCpos.le
    · have hxlt1 : x < 1 := lt_of_not_ge hx1
      have h1b : 0 < 1 - b := by linarith
      have hlog_neg : Real.logb 2 x < 0 := Real.logb_neg one_lt_two hxpos hxlt1
      let t : ℝ := -Real.logb 2 x / (1 - b)
      have ht_pos : 0 < t := div_pos (neg_pos.mpr hlog_neg) h1b
      have hx_pow : x = (2 : ℝ) ^ (-(1 - b) * t) := by
        have hexp : -(1 - b) * t = Real.logb 2 x := by
          dsimp [t]
          field_simp [h1b.ne']
        rw [hexp, Real.rpow_logb two_pos (by norm_num) hxpos]
      have hx_rpow_eq : x * (2 : ℝ) ^ ((1 - a) * t) = x ^ ((a - b) / (1 - b)) := by
        calc x * (2 : ℝ) ^ ((1 - a) * t)
            = (2 : ℝ) ^ (-(1 - b) * t) * (2 : ℝ) ^ ((1 - a) * t) := by rw [← hx_pow]
          _ = (2 : ℝ) ^ (-(1 - b) * t + (1 - a) * t) := (Real.rpow_add two_pos _ _).symm
          _ = (2 : ℝ) ^ ((-(1 - b) * t) * ((a - b) / (1 - b))) := by
              congr 1
              field_simp [h1b.ne']
              ring
          _ = ((2 : ℝ) ^ (-(1 - b) * t)) ^ ((a - b) / (1 - b)) := Real.rpow_mul two_pos.le _ _
          _ = x ^ ((a - b) / (1 - b)) := by rw [← hx_pow]
      have h2_rpow_eq : (2 : ℝ) ^ ((b - a) * t) = x ^ ((a - b) / (1 - b)) := by
        calc (2 : ℝ) ^ ((b - a) * t)
            = (2 : ℝ) ^ ((-(1 - b) * t) * ((a - b) / (1 - b))) := by
              congr 1
              field_simp [h1b.ne']
              ring
          _ = ((2 : ℝ) ^ (-(1 - b) * t)) ^ ((a - b) / (1 - b)) := Real.rpow_mul two_pos.le _ _
          _ = x ^ ((a - b) / (1 - b)) := by rw [← hx_pow]
      let N : ℕ := ⌊t⌋₊
      have hN_le : (N : ℝ) ≤ t := Nat.floor_le ht_pos.le
      have ht_lt : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
      have hsplit : ∑' n : ℕ, f n = (∑ n ∈ Finset.range N, f n) + ∑' k : ℕ, f (k + N) :=
        (hf_sum.sum_add_tsum_nat_add N).symm
      have hhead : ∑ n ∈ Finset.range N, f n ≤ (r₁ / (r₁ - 1)) * x ^ ((a - b) / (1 - b)) := by
        have h1 : ∑ n ∈ Finset.range N, f n ≤ x * r₁ * ∑ n ∈ Finset.range N, r₁ ^ n := by
          calc ∑ n ∈ Finset.range N, f n
              ≤ ∑ n ∈ Finset.range N, (x * r₁) * r₁ ^ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                have h := hf_le_r1 n
                simpa [pow_succ', mul_assoc] using h
            _ = x * r₁ * ∑ n ∈ Finset.range N, r₁ ^ n := by rw [← Finset.mul_sum]
        have hgeom : ∑ n ∈ Finset.range N, r₁ ^ n = (r₁ ^ N - 1) / (r₁ - 1) :=
          geom_sum_eq hr₁_gt.ne' N
        have hr1_N : r₁ ^ N ≤ (2 : ℝ) ^ ((1 - a) * t) := by
          dsimp [r₁]
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left hN_le (by linarith))
        have hr1_sub : 0 < r₁ - 1 := sub_pos.mpr hr₁_gt
        have h2 : x * r₁ * ((r₁ ^ N - 1) / (r₁ - 1)) ≤ (r₁ / (r₁ - 1)) * (x * r₁ ^ N) := by
          have hsub : r₁ ^ N - 1 ≤ r₁ ^ N := by linarith
          calc x * r₁ * ((r₁ ^ N - 1) / (r₁ - 1))
              ≤ x * r₁ * (r₁ ^ N / (r₁ - 1)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hr1_sub.le)
                  (mul_nonneg hxpos.le (by linarith))
            _ = (r₁ / (r₁ - 1)) * (x * r₁ ^ N) := by ring
        calc ∑ n ∈ Finset.range N, f n
            ≤ x * r₁ * ((r₁ ^ N - 1) / (r₁ - 1)) := by rwa [hgeom] at h1
          _ ≤ (r₁ / (r₁ - 1)) * (x * r₁ ^ N) := h2
          _ ≤ (r₁ / (r₁ - 1)) * (x * (2 : ℝ) ^ ((1 - a) * t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1_N hxpos.le)
                (div_nonneg (by linarith) hr1_sub.le)
          _ = (r₁ / (r₁ - 1)) * x ^ ((a - b) / (1 - b)) := by rw [hx_rpow_eq]
      have htail : ∑' k : ℕ, f (k + N) ≤ (1 / (1 - r₂)) * x ^ ((a - b) / (1 - b)) := by
        have hterm : ∀ k : ℕ, f (k + N) ≤ r₂ ^ (N + 1) * r₂ ^ k := by
          intro k
          have h := hf_le_r2 (k + N)
          have hpow : r₂ ^ (k + N + 1) = r₂ ^ (N + 1) * r₂ ^ k := by
            rw [← pow_add]
            congr 1
            omega
          rwa [hpow] at h
        have hf_shift : Summable (fun k : ℕ => f (k + N)) :=
          (summable_nat_add_iff N).mpr hf_sum
        have hgeom_shift : Summable (fun k : ℕ => r₂ ^ (N + 1) * r₂ ^ k) :=
          (summable_geometric_of_lt_one hr₂_pos.le hr₂_lt).mul_left _
        have hle_sum : ∑' k : ℕ, f (k + N) ≤ r₂ ^ (N + 1) / (1 - r₂) := by
          calc ∑' k : ℕ, f (k + N)
              ≤ ∑' k : ℕ, r₂ ^ (N + 1) * r₂ ^ k := hf_shift.tsum_le_tsum hterm hgeom_shift
            _ = r₂ ^ (N + 1) / (1 - r₂) := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one hr₂_pos.le hr₂_lt]
                ring
        have hr2_N1 : r₂ ^ (N + 1) ≤ (2 : ℝ) ^ ((b - a) * t) := by
          dsimp [r₂]
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          push_cast
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonpos_left ht_lt.le (by linarith))
        calc ∑' k : ℕ, f (k + N)
            ≤ (1 / (1 - r₂)) * r₂ ^ (N + 1) := by simpa [div_eq_mul_inv, mul_comm] using hle_sum
          _ ≤ (1 / (1 - r₂)) * (2 : ℝ) ^ ((b - a) * t) :=
              mul_le_mul_of_nonneg_left hr2_N1 (one_div_nonneg.mpr (sub_pos.mpr hr₂_lt).le)
          _ = (1 / (1 - r₂)) * x ^ ((a - b) / (1 - b)) := by rw [h2_rpow_eq]
      calc ∑' n : ℕ, f n
          = (∑ n ∈ Finset.range N, f n) + ∑' k : ℕ, f (k + N) := hsplit
        _ ≤ (r₁ / (r₁ - 1)) * x ^ ((a - b) / (1 - b)) +
              (1 / (1 - r₂)) * x ^ ((a - b) / (1 - b)) := add_le_add hhead htail
        _ = C * x ^ ((a - b) / (1 - b)) := by dsimp [C]; ring
        _ ≤ C * max (x ^ ((a - b) / (1 - b))) x :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hCpos.le
