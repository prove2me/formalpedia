-- Prove2me | solution 1 for QVolTransducer.lemma_9_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:32.021063+00:00
-- url     : https://prove2.me/submissions/49125eed-b750-4f0f-afbd-26c9af064ed4

import Mathlib
import Definitions.hex_f2.hex_65.Def_QVolTransducer_coolSched

set_option autoImplicit false

open QVolTransducer

namespace L918

lemma succ_eq (d : ℕ) (R β₀ : ℝ) (j : ℕ) :
    coolSched d R β₀ (j + 1) =
      if 1 / (2 * R) ^ 2 < coolSched d R β₀ j then
        coolSched d R β₀ j *
          (1 - max (1 / (8 * Real.sqrt d)) (1 / (8 * R * Real.sqrt (coolSched d R β₀ j))))
      else 0 := by
  rw [coolSched]

lemma zero_eq (d : ℕ) (R β₀ : ℝ) : coolSched d R β₀ 0 = β₀ := by
  rw [coolSched]

lemma log_inv_one_sub_ge {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : x ≤ Real.log (1 / (1 - x)) := by
  rw [one_div, Real.log_inv]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
  linarith

section

variable {d : ℕ} {R β₀ : ℝ} (hd : 3 ≤ d) (hR : 1 ≤ R)
include hd hR

lemma T_lt : 1 / (2 * R) ^ 2 < (d : ℝ) / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg R]

lemma sqrt_dR : Real.sqrt ((d : ℝ) / R ^ 2) = Real.sqrt d / R := by
  have hR0 : 0 < R := by linarith
  rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ R ^ 2), Real.sqrt_sq hR0.le]

/-- Phase-1 step. -/
lemma step1 (j : ℕ) (h : (d : ℝ) / R ^ 2 ≤ coolSched d R β₀ j) :
    coolSched d R β₀ (j + 1) = coolSched d R β₀ j * (1 - 1 / (8 * Real.sqrt d)) := by
  have hR0 : 0 < R := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  rw [succ_eq, if_pos (lt_of_lt_of_le (T_lt hd hR) h)]
  congr 2
  apply max_eq_left
  have hsq : Real.sqrt d / R ≤ Real.sqrt (coolSched d R β₀ j) := by
    rw [← sqrt_dR hd hR]
    exact Real.sqrt_le_sqrt h
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have : 8 * Real.sqrt d ≤ 8 * R * Real.sqrt (coolSched d R β₀ j) := by
    have := mul_le_mul_of_nonneg_left hsq hR0.le
    rw [mul_div_cancel₀ _ hR0.ne'] at this
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) this

/-- Phase-2 step. -/
lemma step2 (j : ℕ) (hT : 1 / (2 * R) ^ 2 < coolSched d R β₀ j)
    (h : coolSched d R β₀ j ≤ (d : ℝ) / R ^ 2) :
    coolSched d R β₀ (j + 1) =
      coolSched d R β₀ j * (1 - 1 / (8 * R * Real.sqrt (coolSched d R β₀ j))) := by
  have hR0 : 0 < R := by linarith
  have hβpos : 0 < coolSched d R β₀ j := lt_of_le_of_lt (by positivity) hT
  rw [succ_eq, if_pos hT]
  congr 2
  apply max_eq_right
  have hsq : Real.sqrt (coolSched d R β₀ j) ≤ Real.sqrt d / R := by
    rw [← sqrt_dR hd hR]
    exact Real.sqrt_le_sqrt h
  have hs : 0 < Real.sqrt (coolSched d R β₀ j) := Real.sqrt_pos.mpr hβpos
  have : 8 * R * Real.sqrt (coolSched d R β₀ j) ≤ 8 * Real.sqrt d := by
    have := mul_le_mul_of_nonneg_left hsq hR0.le
    rw [mul_div_cancel₀ _ hR0.ne'] at this
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) this

lemma step3 (j : ℕ) (h : coolSched d R β₀ j ≤ 1 / (2 * R) ^ 2) :
    coolSched d R β₀ (j + 1) = 0 := by
  rw [succ_eq, if_neg (not_lt.mpr h)]

/-- The max factor is in `(0, 1)` when `β_j > T`. -/
lemma factor_bounds (j : ℕ) (hT : 1 / (2 * R) ^ 2 < coolSched d R β₀ j) :
    0 < 1 - max (1 / (8 * Real.sqrt d)) (1 / (8 * R * Real.sqrt (coolSched d R β₀ j))) ∧
    1 - max (1 / (8 * Real.sqrt d)) (1 / (8 * R * Real.sqrt (coolSched d R β₀ j))) ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (1 : ℝ) ≤ d := by linarith
  have hβpos : 0 < coolSched d R β₀ j := lt_of_le_of_lt (by positivity) hT
  have hs : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd0
  have hsb : 1 / (2 * R) < Real.sqrt (coolSched d R β₀ j) := by
    rw [show (1 / (2 * R)) = Real.sqrt ((1 / (2 * R)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by rwa [div_pow, one_pow])
  have h1 : 1 / (8 * Real.sqrt d) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h2 : 1 / (8 * R * Real.sqrt (coolSched d R β₀ j)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : 8 * R * (1 / (2 * R)) = 4 := by field_simp; norm_num
    nlinarith [mul_lt_mul_of_pos_left hsb (by positivity : (0:ℝ) < 8 * R)]
  constructor
  · have := max_lt h1 h2
    linarith
  · have : 0 ≤ max (1 / (8 * Real.sqrt d)) (1 / (8 * R * Real.sqrt (coolSched d R β₀ j))) :=
      le_max_of_le_left (by positivity)
    linarith

lemma pos_succ (j : ℕ) (hT : 1 / (2 * R) ^ 2 < coolSched d R β₀ j) :
    0 < coolSched d R β₀ (j + 1) := by
  have hR0 : 0 < R := by linarith
  have hβpos : 0 < coolSched d R β₀ j := lt_of_le_of_lt (by positivity) hT
  rw [succ_eq, if_pos hT]
  exact mul_pos hβpos (factor_bounds hd hR j hT).1

lemma nonneg_anti (hβ₀ : 0 ≤ β₀) :
    ∀ j, 0 ≤ coolSched d R β₀ j ∧ coolSched d R β₀ (j + 1) ≤ coolSched d R β₀ j := by
  have hR0 : 0 < R := by linarith
  intro j
  induction j with
  | zero =>
    rw [zero_eq]
    refine ⟨hβ₀, ?_⟩
    rw [succ_eq, zero_eq]
    split_ifs with h
    · have hf := factor_bounds hd hR 0 (by rwa [zero_eq])
      rw [zero_eq] at hf
      nlinarith [hf.2]
    · exact hβ₀
  | succ j ih =>
    have h0 : 0 ≤ coolSched d R β₀ (j + 1) := by
      rw [succ_eq]
      split_ifs with h
      · exact mul_nonneg ih.1 (factor_bounds hd hR j h).1.le
      · exact le_refl 0
    refine ⟨h0, ?_⟩
    rw [succ_eq (j := j + 1)]
    split_ifs with h
    · have hf := factor_bounds hd hR (j + 1) h
      nlinarith [hf.2]
    · exact h0

lemma anti_le (hβ₀ : 0 ≤ β₀) {i j : ℕ} (hij : i ≤ j) : coolSched d R β₀ j ≤ coolSched d R β₀ i := by
  induction hij with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (nonneg_anti hd hR hβ₀ _).2 ih

end

/-- Telescoping of logarithms. -/
lemma log_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (hpos : ∀ j, a ≤ j → j ≤ b → 0 < f j) :
    Real.log (f a / f b) = ∑ j ∈ Finset.Ico a b, Real.log (f j / f (j + 1)) := by
  induction hab with
  | refl => simp [div_self (hpos a le_rfl le_rfl).ne']
  | @step m hm ih =>
    have hm' : a ≤ m := hm
    rw [Finset.sum_Ico_succ_top hm', ← ih (fun j h1 h2 => hpos j h1 (by omega))]
    have h1 := hpos a le_rfl (by omega)
    have h2 := hpos m hm' (by omega)
    have h3 := hpos (m + 1) (by omega) le_rfl
    rw [Real.log_div h1.ne' h3.ne', Real.log_div h1.ne' h2.ne', Real.log_div h2.ne' h3.ne']
    ring

end L918

set_option maxHeartbeats 1000000 in
theorem solution (d : ℕ) (R β₀ : ℝ) (hd : 3 ≤ d) (hR : 1 ≤ R) (hβ₀ : (d : ℝ) ≤ β₀) :
    ∃ ℓ₁ ℓ₂ ℓ : ℕ,
      IsLeast {j : ℕ | 1 ≤ j ∧ coolSched d R β₀ j ≤ d / R ^ 2} ℓ₁ ∧
      IsLeast {j : ℕ | 1 ≤ j ∧ coolSched d R β₀ (j + ℓ₁) ≤ 1 / (2 * R) ^ 2} ℓ₂ ∧
      IsLeast {j : ℕ | coolSched d R β₀ j = 0} ℓ ∧
      (∀ a b : ℕ, a < b → b < ℓ₁ →
        ((b : ℝ) - a ≤ 16 * Real.sqrt d *
            Real.log (coolSched d R β₀ a / coolSched d R β₀ b) ∧
          ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (coolSched d R β₀ j) ≤
            16 * Real.sqrt d / Real.sqrt (coolSched d R β₀ (b - 1)) *
              Real.log (coolSched d R β₀ a / coolSched d R β₀ b))) ∧
      (∀ a b : ℕ, ℓ₁ ≤ a → a < b → b < ℓ₁ + ℓ₂ →
        ((b : ℝ) - a ≤ 16 * R * Real.sqrt (coolSched d R β₀ a) *
            Real.log (coolSched d R β₀ a / coolSched d R β₀ b) ∧
          ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (coolSched d R β₀ j) ≤
            16 * R * Real.log (coolSched d R β₀ a / coolSched d R β₀ b))) ∧
      (ℓ₁ : ℝ) ≤ 1 + 16 * Real.sqrt d * Real.log (β₀ * R ^ 2 / d) ∧
      (ℓ₂ : ℝ) ≤ 1 + 16 * Real.sqrt d * Real.log d ∧
      ℓ = ℓ₁ + ℓ₂ + 1 := by

  classical
  have hR0 : 0 < R := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have hβ₀pos : 0 < β₀ := by linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hs1 : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; linarith
  set β : ℕ → ℝ := coolSched d R β₀ with hβ
  set T : ℝ := 1 / (2 * R) ^ 2 with hTdef
  set D : ℝ := (d : ℝ) / R ^ 2 with hDdef
  set c₁ : ℝ := 1 / (8 * Real.sqrt d) with hc₁
  set q : ℝ := 1 - c₁ with hq
  have hTpos : 0 < T := by positivity
  have hDpos : 0 < D := by positivity
  have hTD : T < D := L918.T_lt hd hR
  have hDβ₀ : D ≤ β₀ := by
    rw [hDdef, div_le_iff₀ (by positivity)]
    have hR2 : (0:ℝ) ≤ R ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hβ₀pos.le hR2]
  have hc₁pos : 0 < c₁ := by positivity
  have hc₁le : c₁ ≤ 1 / 8 := by
    rw [hc₁]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hβ0 : β 0 = β₀ := L918.zero_eq d R β₀
  have hnn : ∀ j, 0 ≤ β j := fun j => (L918.nonneg_anti hd hR hβ₀pos.le j).1
  have hanti : ∀ i j, i ≤ j → β j ≤ β i := fun i j h => L918.anti_le hd hR hβ₀pos.le h
  have hstep1 : ∀ j, D ≤ β j → β (j + 1) = β j * q := fun j h => L918.step1 hd hR j h
  have hgeo : ∀ j, (∀ i, i < j → D ≤ β i) → β j = β₀ * q ^ j := by
    intro j
    induction j with
    | zero => intro _; simp [hβ0]
    | succ j ih =>
      intro h
      rw [hstep1 j (h j (Nat.lt_succ_self j)), ih (fun i hi => h i (by omega)), pow_succ]
      ring
  -- existence of ℓ₁
  have hex1 : ∃ j, 1 ≤ j ∧ β j ≤ D := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hDpos hβ₀pos) hq1
    by_contra hcon
    push Not at hcon
    have hall : ∀ i, D ≤ β i := by
      intro i
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, hβ0]; exact hDβ₀
      · exact (hcon i h).le
    have h1 := hgeo (N + 1) (fun i _ => hall i)
    have h2 := hcon (N + 1) (by omega)
    rw [h1] at h2
    have : β₀ * q ^ (N + 1) < D := by
      calc β₀ * q ^ (N + 1) ≤ β₀ * q ^ N := by
            apply mul_le_mul_of_nonneg_left _ hβ₀pos.le
            exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ N)
        _ < β₀ * (D / β₀) := mul_lt_mul_of_pos_left hN hβ₀pos
        _ = D := by field_simp
    linarith
  set ℓ₁ := Nat.find hex1 with hℓ₁
  have hℓ₁spec : 1 ≤ ℓ₁ ∧ β ℓ₁ ≤ D := Nat.find_spec hex1
  have hℓ₁min : ∀ i, i < ℓ₁ → D ≤ β i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, hβ0]; exact hDβ₀
    · have := Nat.find_min hex1 hi
      push Not at this
      exact (this h).le
  -- β ℓ₁ > T
  have hβℓ₁T : T < β ℓ₁ := by
    have h1 := hℓ₁min (ℓ₁ - 1) (by omega)
    have h2 : β ℓ₁ = β (ℓ₁ - 1) * q := by
      have := hstep1 (ℓ₁ - 1) h1
      rw [Nat.sub_add_cancel hℓ₁spec.1] at this
      exact this
    rw [h2]
    have hq78 : 7 / 8 ≤ q := by linarith
    have hDT : T < D * (7 / 8) := by
      rw [hTdef, hDdef]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg R]
    calc T < D * (7 / 8) := hDT
      _ ≤ β (ℓ₁ - 1) * q := mul_le_mul h1 hq78 (by norm_num) (hnn _)
  -- phase 2 step facts
  have hle_D : ∀ j, ℓ₁ ≤ j → β j ≤ D := fun j hj => le_trans (hanti ℓ₁ j hj) hℓ₁spec.2
  have hstep2 : ∀ j, ℓ₁ ≤ j → T < β j →
      β (j + 1) = β j * (1 - 1 / (8 * R * Real.sqrt (β j))) :=
    fun j hj hT => L918.step2 hd hR j hT (hle_D j hj)
  have hsqrt_dec : ∀ j, ℓ₁ ≤ j → T < β j →
      Real.sqrt (β (j + 1)) ≤ Real.sqrt (β j) - 1 / (16 * R) := by
    intro j hj hT
    have hβpos : 0 < β j := lt_trans hTpos hT
    have hsb : 1 / (2 * R) < Real.sqrt (β j) := by
      rw [show (1 / (2 * R)) = Real.sqrt ((1 / (2 * R)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_pow, one_pow]; exact hT)
    have hsj : 0 < Real.sqrt (β j) := Real.sqrt_pos.mpr hβpos
    have hsq : Real.sqrt (β j) ^ 2 = β j := Real.sq_sqrt hβpos.le
    have hnonneg : 0 ≤ Real.sqrt (β j) - 1 / (16 * R) := by
      have : 1 / (16 * R) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    rw [hstep2 j hj hT]
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have e0 : β j / (8 * R * Real.sqrt (β j)) = Real.sqrt (β j) / (8 * R) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have : Real.sqrt (β j) * (8 * R * Real.sqrt (β j)) = 8 * R * (Real.sqrt (β j)) ^ 2 := by
        ring
      rw [this, hsq]
      ring
    have e1 : β j * (1 - 1 / (8 * R * Real.sqrt (β j))) = β j - Real.sqrt (β j) / (8 * R) := by
      calc β j * (1 - 1 / (8 * R * Real.sqrt (β j)))
          = β j - β j / (8 * R * Real.sqrt (β j)) := by ring
        _ = β j - Real.sqrt (β j) / (8 * R) := by rw [e0]
    rw [e1]
    have e2 : (Real.sqrt (β j) - 1 / (16 * R)) ^ 2 =
        β j - Real.sqrt (β j) / (8 * R) + 1 / (256 * R ^ 2) := by
      rw [sub_sq, hsq]
      field_simp
      ring
    rw [e2]
    have : (0:ℝ) ≤ 1 / (256 * R ^ 2) := by positivity
    linarith
  -- existence of ℓ₂
  have hex2 : ∃ j, 1 ≤ j ∧ β (j + ℓ₁) ≤ T := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ j, T < β (ℓ₁ + j) := by
      intro j
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, add_zero]; exact hβℓ₁T
      · rw [add_comm]; exact hcon j h
    have hdec : ∀ j : ℕ, Real.sqrt (β (ℓ₁ + j)) ≤ Real.sqrt (β ℓ₁) - j / (16 * R) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hsqrt_dec (ℓ₁ + j) (by omega) (hall j)
        rw [show ℓ₁ + (j + 1) = ℓ₁ + j + 1 by ring]
        push_cast
        have e : (↑j + 1) / (16 * R) = ↑j / (16 * R) + 1 / (16 * R) := by ring
        rw [e]
        linarith
    set N := ⌈16 * R * Real.sqrt (β ℓ₁)⌉₊ + 1 with hN
    have hNgt : 16 * R * Real.sqrt (β ℓ₁) < N := by
      rw [hN]; push_cast
      have := Nat.le_ceil (16 * R * Real.sqrt (β ℓ₁))
      linarith
    have h1 := hdec N
    have h2 : Real.sqrt (β ℓ₁) - N / (16 * R) < 0 := by
      rw [sub_neg, lt_div_iff₀ (by positivity)]
      linarith
    have h3 := Real.sqrt_nonneg (β (ℓ₁ + N))
    linarith
  set ℓ₂ := Nat.find hex2 with hℓ₂
  have hℓ₂spec : 1 ≤ ℓ₂ ∧ β (ℓ₂ + ℓ₁) ≤ T := Nat.find_spec hex2
  have hℓ₂min : ∀ j, j < ℓ₂ → T < β (j + ℓ₁) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, zero_add]; exact hβℓ₁T
    · have := Nat.find_min hex2 hj
      push Not at this
      exact this h
  have hph2 : ∀ j, ℓ₁ ≤ j → j < ℓ₁ + ℓ₂ → T < β j := by
    intro j h1 h2
    have := hℓ₂min (j - ℓ₁) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  -- phase 1 claims
  have hpos1 : ∀ j, j < ℓ₁ → 0 < β j := fun j hj => lt_of_lt_of_le hDpos (hℓ₁min j hj)
  have claim1 : ∀ a b : ℕ, a < b → b < ℓ₁ →
      ((b : ℝ) - a ≤ 16 * Real.sqrt d * Real.log (β a / β b) ∧
        ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (β j) ≤
          16 * Real.sqrt d / Real.sqrt (β (b - 1)) * Real.log (β a / β b)) := by
    intro a b hab hb
    have hlog : Real.log (β a / β b) = ((b : ℝ) - a) * Real.log (1 / q) := by
      rw [L918.log_telescope β a b hab.le (fun j _ h2 => hpos1 j (by omega))]
      have : ∀ j ∈ Finset.Ico a b, Real.log (β j / β (j + 1)) = Real.log (1 / q) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [hstep1 j (hℓ₁min j (by omega))]
        have hβj := hpos1 j (by omega)
        congr 1
        field_simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hab.le]
    have hlq : c₁ ≤ Real.log (1 / q) := L918.log_inv_one_sub_ge hc₁pos (by linarith)
    have hba : (0:ℝ) < (b : ℝ) - a := by
      have : (a : ℝ) < b := by exact_mod_cast hab
      linarith
    have hlogpos : 0 ≤ Real.log (β a / β b) := by
      rw [hlog]; exact mul_nonneg hba.le (le_trans hc₁pos.le hlq)
    have c1 : (b : ℝ) - a ≤ 16 * Real.sqrt d * Real.log (β a / β b) := by
      rw [hlog]
      have h8 : 8 * Real.sqrt d * c₁ = 1 := by rw [hc₁]; field_simp
      have : (b : ℝ) - a = ((b : ℝ) - a) * (8 * Real.sqrt d * c₁) := by rw [h8, mul_one]
      calc (b : ℝ) - a = ((b : ℝ) - a) * (8 * Real.sqrt d * c₁) := this
        _ ≤ ((b : ℝ) - a) * (8 * Real.sqrt d * Real.log (1 / q)) := by
          apply mul_le_mul_of_nonneg_left _ hba.le
          exact mul_le_mul_of_nonneg_left hlq (by positivity)
        _ ≤ 16 * Real.sqrt d * (((b : ℝ) - a) * Real.log (1 / q)) := by
          have : 0 ≤ ((b : ℝ) - a) * Real.log (1 / q) := by
            rw [← hlog]; exact hlogpos
          nlinarith
    refine ⟨c1, ?_⟩
    have hb1 : 0 < β (b - 1) := hpos1 (b - 1) (by omega)
    have hsb1 : 0 < Real.sqrt (β (b - 1)) := Real.sqrt_pos.mpr hb1
    calc ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (β j)
        ≤ ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (β (b - 1)) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Ico] at hj
          apply one_div_le_one_div_of_le hsb1
          exact Real.sqrt_le_sqrt (hanti j (b - 1) (by omega))
      _ = ((b : ℝ) - a) / Real.sqrt (β (b - 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab.le]
          ring
      _ ≤ 16 * Real.sqrt d / Real.sqrt (β (b - 1)) * Real.log (β a / β b) := by
          rw [div_mul_eq_mul_div, mul_assoc]
          exact div_le_div_of_nonneg_right (by linarith) hsb1.le
  -- phase 2 claims
  have claim2 : ∀ a b : ℕ, ℓ₁ ≤ a → a < b → b < ℓ₁ + ℓ₂ →
      ((b : ℝ) - a ≤ 16 * R * Real.sqrt (β a) * Real.log (β a / β b) ∧
        ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (β j) ≤ 16 * R * Real.log (β a / β b)) := by
    intro a b ha hab hb
    have hposj : ∀ j, a ≤ j → j ≤ b → 0 < β j :=
      fun j h1 h2 => lt_trans hTpos (hph2 j (by omega) (by omega))
    have hsum : ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (β j) ≤ 8 * R * Real.log (β a / β b) := by
      rw [L918.log_telescope β a b hab.le hposj, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hT := hph2 j (by omega) (by omega)
      have hβj : 0 < β j := lt_trans hTpos hT
      have hsj : 0 < Real.sqrt (β j) := Real.sqrt_pos.mpr hβj
      have hsb : 1 / (2 * R) < Real.sqrt (β j) := by
        rw [show (1 / (2 * R)) = Real.sqrt ((1 / (2 * R)) ^ 2) by
          rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_pow, one_pow]; exact hT)
      have hx1 : 1 / (8 * R * Real.sqrt (β j)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : 8 * R * (1 / (2 * R)) = 4 := by field_simp; norm_num
        nlinarith [mul_lt_mul_of_pos_left hsb (by positivity : (0:ℝ) < 8 * R)]
      have hx0 : 0 < 1 / (8 * R * Real.sqrt (β j)) := by positivity
      rw [hstep2 j (by omega) hT]
      have : β j / (β j * (1 - 1 / (8 * R * Real.sqrt (β j)))) =
          1 / (1 - 1 / (8 * R * Real.sqrt (β j))) := by
        field_simp
      rw [this]
      have hl := L918.log_inv_one_sub_ge hx0 hx1
      have e : 1 / Real.sqrt (β j) = 8 * R * (1 / (8 * R * Real.sqrt (β j))) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have hlogpos : 0 ≤ Real.log (β a / β b) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (hposj b (by omega) le_rfl), one_mul]
      exact hanti a b hab.le
    have hsa : 0 < Real.sqrt (β a) := Real.sqrt_pos.mpr (hposj a le_rfl (by omega))
    constructor
    · calc (b : ℝ) - a = ∑ j ∈ Finset.Ico a b, (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab.le, mul_one]
        _ ≤ ∑ j ∈ Finset.Ico a b, Real.sqrt (β a) * (1 / Real.sqrt (β j)) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Ico] at hj
            have hsj : 0 < Real.sqrt (β j) := Real.sqrt_pos.mpr (hposj j hj.1 (by omega))
            rw [mul_one_div, le_div_iff₀ hsj, one_mul]
            exact Real.sqrt_le_sqrt (hanti a j hj.1)
        _ = Real.sqrt (β a) * ∑ j ∈ Finset.Ico a b, 1 / Real.sqrt (β j) := by
            rw [Finset.mul_sum]
        _ ≤ Real.sqrt (β a) * (8 * R * Real.log (β a / β b)) :=
            mul_le_mul_of_nonneg_left hsum hsa.le
        _ ≤ 16 * R * Real.sqrt (β a) * Real.log (β a / β b) := by
            have : 0 ≤ Real.sqrt (β a) * R * Real.log (β a / β b) := by positivity
            nlinarith
    · have : 0 ≤ R * Real.log (β a / β b) := by positivity
      linarith
  -- ℓ₂ bound
  have hℓ₂bound : (ℓ₂ : ℝ) ≤ 1 + 16 * Real.sqrt d * Real.log d := by
    have hdec : ∀ i : ℕ, i < ℓ₂ →
        Real.sqrt (β (ℓ₁ + i)) ≤ Real.sqrt (β ℓ₁) - i / (16 * R) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hsqrt_dec (ℓ₁ + i) (by omega) (hph2 (ℓ₁ + i) (by omega) (by omega))
        rw [show ℓ₁ + (i + 1) = ℓ₁ + i + 1 by ring]
        push_cast
        have e : (↑i + 1) / (16 * R) = ↑i / (16 * R) + 1 / (16 * R) := by ring
        rw [e]
        have := ih (by omega)
        linarith
    have h1 := hdec (ℓ₂ - 1) (by omega)
    have hT := hph2 (ℓ₁ + (ℓ₂ - 1)) (by omega) (by omega)
    have hsb : 1 / (2 * R) < Real.sqrt (β (ℓ₁ + (ℓ₂ - 1))) := by
      rw [show (1 / (2 * R)) = Real.sqrt ((1 / (2 * R)) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_pow, one_pow]; exact hT)
    have hsl : Real.sqrt (β ℓ₁) ≤ Real.sqrt d / R := by
      rw [← L918.sqrt_dR hd hR]
      exact Real.sqrt_le_sqrt hℓ₁spec.2
    have h2 : ((ℓ₂ - 1 : ℕ) : ℝ) / (16 * R) < Real.sqrt d / R - 1 / (2 * R) := by linarith
    have h3 : ((ℓ₂ - 1 : ℕ) : ℝ) < 16 * Real.sqrt d - 8 := by
      have e : Real.sqrt d / R - 1 / (2 * R) = (16 * Real.sqrt d - 8) / (16 * R) := by
        field_simp
        ring
      rw [e, div_lt_div_iff_of_pos_right (by positivity)] at h2
      exact h2
    have hlogd : 1 < Real.log d := by
      rw [Real.lt_log_iff_exp_lt hdpos]
      have := Real.exp_one_lt_d9
      linarith
    rw [Nat.cast_sub hℓ₂spec.1] at h3
    push_cast at h3
    have := mul_nonneg hs.le (show (0:ℝ) ≤ Real.log d - 1 by linarith)
    linarith
  -- ℓ₁ bound
  have hℓ₁bound : (ℓ₁ : ℝ) ≤ 1 + 16 * Real.sqrt d * Real.log (β₀ * R ^ 2 / d) := by
    have hge1 : 1 ≤ β₀ * R ^ 2 / d := by
      rw [le_div_iff₀ hdpos, one_mul]
      have hR2 : (0:ℝ) ≤ R ^ 2 - 1 := by nlinarith
      nlinarith [mul_nonneg hβ₀pos.le hR2]
    have hlog0 : 0 ≤ Real.log (β₀ * R ^ 2 / d) := Real.log_nonneg hge1
    rcases Nat.lt_or_ge ℓ₁ 2 with h | h
    · have : ℓ₁ = 1 := by omega
      rw [this]
      push_cast
      have : 0 ≤ 16 * Real.sqrt d * Real.log (β₀ * R ^ 2 / d) := by positivity
      linarith
    · have hc := (claim1 0 (ℓ₁ - 1) (by omega) (by omega)).1
      rw [hβ0] at hc
      have hb : D ≤ β (ℓ₁ - 1) := hℓ₁min (ℓ₁ - 1) (by omega)
      have hlog : Real.log (β₀ / β (ℓ₁ - 1)) ≤ Real.log (β₀ * R ^ 2 / d) := by
        apply Real.log_le_log (div_pos hβ₀pos (lt_of_lt_of_le hDpos hb))
        rw [show β₀ * R ^ 2 / d = β₀ / D by rw [hDdef]; field_simp]
        exact div_le_div_of_nonneg_left hβ₀pos.le hDpos hb
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ₁)] at hc
      push_cast at hc
      nlinarith
  -- ℓ
  have hℓ : IsLeast {j : ℕ | β j = 0} (ℓ₁ + ℓ₂ + 1) := by
    constructor
    · show β (ℓ₁ + ℓ₂ + 1) = 0
      have : β (ℓ₁ + ℓ₂) ≤ T := by rw [add_comm]; exact hℓ₂spec.2
      exact L918.step3 hd hR (ℓ₁ + ℓ₂) this
    · intro j hj
      simp only [Set.mem_setOf_eq] at hj
      by_contra hcon
      push Not at hcon
      rcases Nat.lt_or_ge j ℓ₁ with h1 | h1
      · have := hpos1 j h1
        linarith
      · rcases Nat.lt_or_ge j (ℓ₁ + ℓ₂) with h2 | h2
        · have := hph2 j h1 h2
          linarith
        · have hj' : j = (ℓ₁ + ℓ₂ - 1) + 1 := by omega
          have hT := hph2 (ℓ₁ + ℓ₂ - 1) (by omega) (by omega)
          have := L918.pos_succ hd hR (ℓ₁ + ℓ₂ - 1) hT
          rw [← hj'] at this
          linarith
  refine ⟨ℓ₁, ℓ₂, ℓ₁ + ℓ₂ + 1, ⟨hℓ₁spec, fun j hj => Nat.find_min' hex1 hj⟩,
    ⟨hℓ₂spec, fun j hj => Nat.find_min' hex2 hj⟩, hℓ, claim1, claim2, hℓ₁bound, hℓ₂bound, rfl⟩
