-- Prove2me | solution 1 for GRH.prime_slope_energy_expansion_and_short_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:32:37.427595+00:00
-- url     : https://prove2.me/submissions/513fafe7-c40a-419c-b20f-74a4ac383300

import Mathlib

open Finset ArithmeticFunction

private lemma count_above (Y Z p : ℕ) (hp : Y ≤ p) (a : ℝ) :
    (∑ k ∈ Ico Y Z, if p ≤ k then a else 0) = ((Z-p : ℕ):ℝ)*a := by
  have eqset : (Ico Y Z).filter (fun k => p ≤ k) = Ico p Z := by
    ext k; simp only [mem_filter, mem_Ico]; omega
  rw [← sum_filter, eqset, sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma square_expansion (Y Z : ℕ) (w : ℕ → ℝ) (B : ℝ) :
    let I := Ico Y Z
    (∑ k ∈ I, (B + ∑ p ∈ I, if p ≤ k then w p else 0)^2) =
      ((Z-Y : ℕ):ℝ)*B^2 + 2*B*(∑ p ∈ I, ((Z-p : ℕ):ℝ)*w p) +
      ∑ p ∈ I, ∑ q ∈ I, ((Z-max p q : ℕ):ℝ)*w p*w q := by
  let I := Ico Y Z
  let f (k p : ℕ) := if p ≤ k then w p else 0
  let L (k : ℕ) := ∑ p ∈ I, f k p
  have total : (∑ k ∈ I, L k) = ∑ p ∈ I, ((Z-p:ℕ):ℝ)*w p := by
    change (∑ k ∈ I, ∑ p ∈ I, f k p) = _
    rw [sum_comm]; apply sum_congr rfl; intro p hp
    exact count_above Y Z p (mem_Ico.mp hp).1 (w p)
  have sq_each (k : ℕ) : (L k)^2 = ∑ p ∈ I, ∑ q ∈ I, f k p*f k q := by
    simp only [L, pow_two, sum_mul, mul_sum]
    exact sum_comm
  have squares : (∑ k ∈ I, (L k)^2) =
      ∑ p ∈ I, ∑ q ∈ I, ((Z-max p q:ℕ):ℝ)*w p*w q := by
    simp_rw [sq_each]; rw [sum_comm]; apply sum_congr rfl; intro p hp
    rw [sum_comm]; apply sum_congr rfl; intro q hq
    calc (∑ k ∈ I, f k p*f k q) = ∑ k ∈ I, if max p q ≤ k then w p*w q else 0 := by
           apply sum_congr rfl; intro k _
           by_cases hp' : p ≤ k <;> by_cases hq' : q ≤ k <;> simp [f, hp', hq']
      _ = _ := by simpa only [mul_assoc] using
             count_above Y Z (max p q) ((mem_Ico.mp hp).1.trans (le_max_left _ _)) (w p*w q)
  change (∑ k ∈ I, (B + L k)^2) = _
  have each (k : ℕ) : (B+L k)^2 = B^2 + (2*B)*L k + (L k)^2 := by ring
  simp_rw [each]; rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, total, squares]
  simp [I, nsmul_eq_mul]

theorem solution (Y Z H : ℕ) (hY : 1 ≤ Y) (hYZ : Y ≤ Z) (hZ : Z ≤ 2*Y)
    (b : ℕ → ℝ) (hb : ∀ p, |b p| ≤ 1) (B : ℝ) :
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log p * b p / p else 0
    let I := Ico Y Z
    (∑ k ∈ I, (B + ∑ p ∈ I, if p ≤ k then w p else 0)^2) =
      ((Z-Y : ℕ):ℝ)*B^2 + 2*B*(∑ p ∈ I, ((Z-p : ℕ):ℝ)*w p) +
      (∑ p ∈ I, ∑ q ∈ I, ((Z-max p q : ℕ):ℝ)*w p*w q) ∧
    (∑ p ∈ I, ∑ q ∈ I with p ≤ q ∧ q ≤ p+H, ((Z-q : ℕ):ℝ)*|w p*w q|) ≤
      ((H+1:ℕ):ℝ)*(Real.log (2*(Y:ℝ)))^2 := by
  let w : ℕ → ℝ := fun p => if p.Prime then Real.log p * b p / p else 0
  let I := Ico Y Z
  refine ⟨square_expansion Y Z w B, ?_⟩
  let L := Real.log (2*(Y:ℝ))
  let U := L/(Y:ℝ)
  have hy : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hy1 : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hU : 0 ≤ U := div_nonneg hL hy.le
  have hw (p : ℕ) (hp : p ∈ I) : |w p| ≤ U := by
    obtain ⟨hle,hlt⟩ := mem_Ico.mp hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hY.trans hle
    have hpl : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hpz : (p:ℝ) ≤ 2*Y := by exact_mod_cast (hlt.le.trans hZ)
    by_cases hprime : p.Prime
    · simp only [w, hprime, ↓reduceIte, abs_div, abs_mul, abs_of_nonneg hpl, Nat.abs_cast]
      apply div_le_div₀ hL _ hy (by exact_mod_cast hle)
      calc Real.log p * |b p| ≤ Real.log p := mul_le_of_le_one_right hpl (hb p)
        _ ≤ L := Real.log_le_log (by linarith) hpz
    · simpa [w, hprime] using hU
  have inner (p : ℕ) (hp : p ∈ I) :
      (∑ q ∈ I with p ≤ q ∧ q ≤ p+H, ((Z-q:ℕ):ℝ)*|w p*w q|) ≤
        ((H+1:ℕ):ℝ)*((Y:ℝ)*U^2) := by
    let J := I.filter fun q => p ≤ q ∧ q ≤ p+H
    have hcard : J.card ≤ H+1 := by
      have hsub : J ⊆ Icc p (p+H) := by intro q hq; exact mem_Icc.mpr (mem_filter.mp hq).2
      have h := card_le_card hsub
      rw [Nat.card_Icc] at h; omega
    have term (q : ℕ) (hq : q ∈ J) : ((Z-q:ℕ):ℝ)*|w p*w q| ≤ (Y:ℝ)*U^2 := by
      have hqi := (mem_filter.mp hq).1
      have hyq := (mem_Ico.mp hqi).1
      have hlen : ((Z-q:ℕ):ℝ) ≤ Y := by exact_mod_cast (show Z-q ≤ Y by omega)
      rw [abs_mul, pow_two]
      exact mul_le_mul hlen (mul_le_mul (hw p hp) (hw q hqi) (abs_nonneg _) hU) (by positivity) hy.le
    change (∑ q ∈ J, _) ≤ _
    calc (∑ q ∈ J, ((Z-q:ℕ):ℝ)*|w p*w q|) ≤ ∑ _q ∈ J, (Y:ℝ)*U^2 := sum_le_sum term
      _ = (J.card:ℝ)*((Y:ℝ)*U^2) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  change (∑ p ∈ I, ∑ q ∈ I with p ≤ q ∧ q ≤ p+H, ((Z-q:ℕ):ℝ)*|w p*w q|) ≤ _
  calc _ ≤ ∑ _p ∈ I, ((H+1:ℕ):ℝ)*((Y:ℝ)*U^2) := sum_le_sum inner
    _ = (I.card:ℝ)*(((H+1:ℕ):ℝ)*((Y:ℝ)*U^2)) := by simp [nsmul_eq_mul]
    _ ≤ (Y:ℝ)*(((H+1:ℕ):ℝ)*((Y:ℝ)*U^2)) := by
      have hc : I.card ≤ Y := by change (Ico Y Z).card ≤ _; rw [Nat.card_Ico]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = ((H+1:ℕ):ℝ)*L^2 := by dsimp [U]; field_simp
