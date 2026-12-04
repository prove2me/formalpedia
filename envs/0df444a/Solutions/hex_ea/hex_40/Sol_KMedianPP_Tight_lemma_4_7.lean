-- Prove2me | solution 1 for KMedianPP.Tight.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:02:55.105547+00:00
-- url     : https://prove2.me/submissions/4bcb2ebe-e7a4-4611-a46b-a5d1253bf16f

import Mathlib
import Definitions.hex_05.hex_06.Def_KMedianPP_Tight_EqualMass

set_option autoImplicit false

open KMedianPP.Tight

namespace KMedianPPAux

noncomputable def E (Γ : ℝ) (f : ℕ → ℝ) (r s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), f j * jLaw Γ r s j

theorem jLaw_zero (Γ : ℝ) (r j : ℕ) : jLaw Γ r 0 j = if j = r then 1 else 0 := by
  first | rfl | simp only [jLaw]

theorem jLaw_succ (Γ : ℝ) (r s j : ℕ) :
    jLaw Γ r (s + 1) j =
      Γ / (r + Γ) * jLaw Γ r s j + r / (r + Γ) * jLaw Γ (r - 1) s j := by
  first | rfl | simp only [jLaw]

theorem sup_hi (Γ : ℝ) : ∀ s r j : ℕ, r < j → jLaw Γ r s j = 0 := by
  intro s
  induction s with
  | zero =>
    intro r j h
    rw [jLaw_zero, if_neg (by omega)]
  | succ s ih =>
    intro r j h
    rw [jLaw_succ, ih r j h, ih (r - 1) j (by omega), mul_zero, mul_zero, add_zero]

theorem sup_lo (Γ : ℝ) : ∀ s r j : ℕ, j + s < r → jLaw Γ r s j = 0 := by
  intro s
  induction s with
  | zero =>
    intro r j h
    rw [jLaw_zero, if_neg (by omega)]
  | succ s ih =>
    intro r j h
    rw [jLaw_succ, ih r j (by omega), ih (r - 1) j (by omega), mul_zero, mul_zero, add_zero]

theorem E_zero (Γ : ℝ) (f : ℕ → ℝ) (r : ℕ) : E Γ f r 0 = f r := by
  unfold E
  rw [Finset.sum_eq_single r]
  · rw [jLaw_zero, if_pos rfl, mul_one]
  · intro j _ hj
    rw [jLaw_zero, if_neg hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h

theorem E_succ (Γ : ℝ) (f : ℕ → ℝ) (r s : ℕ) :
    E Γ f r (s + 1) = Γ / (r + Γ) * E Γ f r s + r / (r + Γ) * E Γ f (r - 1) s := by
  have h1 : E Γ f (r - 1) s = ∑ j ∈ Finset.range (r + 1), f j * jLaw Γ (r - 1) s j := by
    rcases r with _ | r
    · rfl
    · unfold E
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun j => f j * jLaw Γ r s j) (r + 1),
        sup_hi Γ s r (r + 1) (Nat.lt_succ_self r), mul_zero, add_zero]
  rw [h1]
  unfold E
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jLaw_succ]
  ring

theorem coef (Γ : ℝ) (hΓ : 0 < Γ) (n : ℕ) :
    0 ≤ Γ / ((n : ℝ) + Γ) ∧ 0 ≤ (n : ℝ) / ((n : ℝ) + Γ) ∧
      Γ / ((n : ℝ) + Γ) + (n : ℝ) / ((n : ℝ) + Γ) = 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < (n : ℝ) + Γ := by linarith
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_div, add_comm, div_self hpos.ne']

theorem comb_le (a b X Y : ℝ) (hb : 0 ≤ b) (hab : a + b = 1) (h : Y ≤ X) :
    a * X + b * Y ≤ X := by
  have e : a * X + b * X = X := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left h hb]

theorem comb_ge (a b X Y : ℝ) (ha : 0 ≤ a) (hab : a + b = 1) (h : X ≤ Y) :
    X ≤ a * Y + b * X := by
  have e : a * X + b * X = X := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left h ha]

theorem dom (Γ : ℝ) (hΓ : 0 < Γ) (f : ℕ → ℝ) (hf : Monotone f) :
    ∀ s r : ℕ, E Γ f r s ≤ E Γ f (r + 1) s := by
  intro s
  induction s with
  | zero =>
    intro r
    rw [E_zero, E_zero]
    exact hf (Nat.le_succ r)
  | succ s ih =>
    intro r
    have hle : E Γ f (r - 1) s ≤ E Γ f r s := by
      rcases r with _ | r
      · exact le_rfl
      · simp only [Nat.add_sub_cancel]
        exact ih r
    rw [E_succ, E_succ]
    simp only [Nat.add_sub_cancel]
    obtain ⟨a0, b0, ab0⟩ := coef Γ hΓ r
    obtain ⟨a1, b1, ab1⟩ := coef Γ hΓ (r + 1)
    exact le_trans (comb_le _ _ _ _ b0 ab0 hle) (comb_ge _ _ _ _ a1 ab1 (ih r))

theorem main_ineq (Γ : ℝ) (hΓ : 0 < Γ) (f : ℕ → ℝ) (hf : Monotone f) (r s : ℕ) :
    E Γ f r s ≤ E Γ f (r + 1) (s + 1) := by
  rw [E_succ]
  simp only [Nat.add_sub_cancel]
  obtain ⟨a1, b1, ab1⟩ := coef Γ hΓ (r + 1)
  exact comb_ge _ _ _ _ a1 ab1 (dom Γ hΓ f hf s r)

theorem charge_nonneg (Δ j : ℕ) : 0 ≤ chargeRatio Δ j := by
  unfold chargeRatio
  split_ifs
  · exact zero_le_one
  · positivity

theorem charge_mono (Δ : ℕ) : Monotone (chargeRatio Δ) := by
  intro j j' h
  have hjj : (j : ℝ) ≤ j' := by exact_mod_cast h
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  unfold chargeRatio
  by_cases h0 : Δ + j = 0
  · by_cases h0' : Δ + j' = 0
    · rw [if_pos h0, if_pos h0']
    · have hj' : (j' : ℝ) ≠ 0 := by exact_mod_cast (by omega : j' ≠ 0)
      have hΔ : (Δ : ℝ) = 0 := by exact_mod_cast (by omega : Δ = 0)
      rw [if_pos h0, if_neg h0', hΔ, zero_add, div_self hj']
  · have h0' : Δ + j' ≠ 0 := by omega
    have hp : (0 : ℝ) < (Δ : ℝ) + j := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hp' : (0 : ℝ) < (Δ : ℝ) + j' := by exact_mod_cast Nat.pos_of_ne_zero h0'
    rw [if_neg h0, if_neg h0', div_le_div_iff₀ hp hp']
    nlinarith [mul_le_mul_of_nonneg_right hjj hΔ0]

theorem E_congr (Γ : ℝ) (f f' : ℕ → ℝ) (r s : ℕ) (h : ∀ j, r ≤ j + s → f j = f' j) :
    E Γ f r s = E Γ f' r s := by
  unfold E
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : r ≤ j + s
  · rw [h j hj]
  · rw [sup_lo Γ s r j (by omega), mul_zero, mul_zero]

theorem part2 (Γ : ℝ) (hΓ : 0 < Γ) (Δ r s : ℕ) (m : ℝ) (hm : m = (r : ℝ) - s + Δ) :
    R Γ r s - m * p Γ Δ r s ≤ R Γ (r + 1) (s + 1) - m * p Γ Δ (r + 1) (s + 1) := by
  have key : ∀ r' s' : ℕ, R Γ r' s' - m * p Γ Δ r' s' =
      E Γ (fun j => (j : ℝ) - m * chargeRatio Δ j) r' s' := by
    intro r' s'
    unfold R p E
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have geq : ∀ j : ℕ, (j : ℝ) - m * chargeRatio Δ j =
      chargeRatio Δ j * ((j : ℝ) - ((r : ℝ) - s)) := by
    intro j
    unfold chargeRatio
    by_cases h0 : Δ + j = 0
    · have hΔ : (Δ : ℝ) = 0 := by exact_mod_cast (by omega : Δ = 0)
      have hj : (j : ℝ) = 0 := by exact_mod_cast (by omega : j = 0)
      rw [if_pos h0, hm, hΔ, hj]
      ring
    · have hpos : (0 : ℝ) < (Δ : ℝ) + j := by exact_mod_cast Nat.pos_of_ne_zero h0
      rw [if_neg h0, hm]
      field_simp
      ring
  obtain ⟨gt, hgt⟩ : ∃ gt : ℕ → ℝ,
      gt = fun j : ℕ => chargeRatio Δ j * max ((j : ℝ) - ((r : ℝ) - s)) 0 := ⟨_, rfl⟩
  have hmono : Monotone gt := by
    intro x y hxy
    have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
    rw [hgt]
    exact mul_le_mul (charge_mono Δ hxy) (max_le_max (by linarith) le_rfl) (le_max_right _ _)
      (charge_nonneg Δ y)
  have hsup : ∀ r' s' : ℕ, (r' : ℝ) - s' = (r : ℝ) - s →
      E Γ (fun j => (j : ℝ) - m * chargeRatio Δ j) r' s' = E Γ gt r' s' := by
    intro r' s' hrs
    refine E_congr Γ _ _ r' s' fun j hj => ?_
    have hj' : (r' : ℝ) ≤ j + s' := by exact_mod_cast hj
    rw [hgt]
    show (j : ℝ) - m * chargeRatio Δ j = chargeRatio Δ j * max ((j : ℝ) - ((r : ℝ) - s)) 0
    rw [geq j, max_eq_left (by linarith)]
  rw [key, key, hsup r s rfl, hsup (r + 1) (s + 1) (by push_cast; ring)]
  exact main_ineq Γ hΓ gt hmono r s

end KMedianPPAux

theorem solution (Γ : ℝ) (hΓ : 0 < Γ) (Δ r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hm : s ≤ r + Δ) :
    p Γ Δ (r - 1) (s - 1) ≤ p Γ Δ r s ∧
    R Γ (r - 1) (s - 1) - ((r : ℝ) + Δ - s) * p Γ Δ (r - 1) (s - 1) ≤
      R Γ r s - ((r : ℝ) + Δ - s) * p Γ Δ r s := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · exact KMedianPPAux.main_ineq Γ hΓ (chargeRatio Δ) (KMedianPPAux.charge_mono Δ) r' s'
  · exact KMedianPPAux.part2 Γ hΓ Δ r' s' _ (by push_cast; ring)
