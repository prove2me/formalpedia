-- Prove2me | solution 1 for StationaryBipMatching.fact_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:35.931199+00:00
-- url     : https://prove2.me/submissions/da4c5d78-9007-4d76-8b79-88543c8de8fd

import Definitions.hex_25.hex_0e.Def_StochasticOrders_Convex_ConvexOrder

open MeasureTheory ProbabilityTheory Real Finset

private def weight (p : ℝ) (n i : ℕ) : ℝ :=
  p ^ i * (1-p) ^ (n-i) * n.choose i

private lemma mass (p : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), weight p n i = 1 := by
  simpa [weight] using (add_pow p (1-p) n).symm

private lemma weightMoment (p : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), weight p n i * i = p*n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', show weight p (n+1) 0 * (0:ℕ) = 0 by simp, add_zero]
    calc
      _ = ∑ i ∈ range (n+1), (p*(n+1)) * weight p n i := by
        apply sum_congr rfl
        intro i hi
        have h : ((n+1 : ℕ) : ℝ) * n.choose i = ((n+1).choose (i+1) : ℝ) * (i+1 : ℕ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n i
        simp only [weight, Nat.add_sub_add_right, pow_succ, Nat.cast_add, Nat.cast_one] at *
        linear_combination -(p^i * p * (1-p)^(n-i)) * h
      _ = _ := by rw [← mul_sum, mass]; simp

private noncomputable def pois (a : ℝ) (n : ℕ) := exp (-a) * a^n / n.factorial

private lemma split_mass (a b : ℝ) (hb : b ≠ 0) (n i : ℕ) (hi : i ≤ n) :
    pois b n * weight (a/b) n i = pois a i * pois (b-a) (n-i) := by
  have hsum : i + (n-i) = n := by omega
  have hfac : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hexp : exp (-b) = exp (-a) * exp (-(b-a)) := by rw [← exp_add]; congr 1; ring
  have hpow : b^n = b^i * b^(n-i) := by rw [← pow_add,hsum]
  unfold pois weight
  rw [show 1-a/b = (b-a)/b by field_simp, div_pow,div_pow,hpow,hexp,← hfac]
  have hc : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  field_simp


theorem solution (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    StochasticOrders.Convex.ConvexOrder (poissonMeasure b.toNNReal) (poissonMeasure a.toNNReal)
      (fun n : ℕ => a * n) (fun n : ℕ => b * n) := by
  intro φ hφ hx hy
  by_cases hb : b = 0
  · have : a = 0 := by linarith
    simp [hb,this]
  have hb' : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
  let p := a/b
  have hp : 0 ≤ p := div_nonneg ha hb'.le
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one hb').mpr hab)
  have step (n : ℕ) : pois b n * φ (a*n) ≤
      ∑ i ∈ range (n+1), (pois a i * φ (b*i)) * pois (b-a) (n-i) := by
    have hw (i : ℕ) (_ : i ∈ range (n+1)) : 0 ≤ weight p n i := by unfold weight; positivity
    have h := hφ.map_sum_le hw (mass p n) (p := fun i : ℕ => b*i) (by simp)
    simp only [smul_eq_mul] at h
    have hm : (∑ i ∈ range (n+1), weight p n i * (b*i)) = a*n := by
      simp_rw [show ∀ i : ℕ, weight p n i * (b*i) = b*(weight p n i * i) by intro; ring]
      rw [← mul_sum,weightMoment]; dsimp [p]; field_simp
    rw [hm] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ pois b n by unfold pois; positivity)
    rw [mul_sum] at h'
    apply h'.trans_eq
    apply sum_congr rfl
    intro i hi
    have he := split_mass a b hb n i (by simpa [Nat.lt_succ_iff] using hi)
    dsimp [p]
    linear_combination (φ (b*i)) * he
  have normY : Summable (fun i : ℕ => ‖pois a i * φ (b*i)‖) := by
    simpa [pois, norm_mul, abs_of_nonneg ha , Function.comp_def,Real.toNNReal_of_nonneg ha] using
      (integrable_poissonMeasure_iff.mp hy)
  have hmass : HasSum (pois (b-a)) 1 := by
    unfold pois
    simpa [Real.toNNReal_of_nonneg (sub_nonneg.mpr hab)] using hasSum_one_poissonMeasure (b-a).toNNReal
  have hn : Summable (fun i => ‖pois (b-a) i‖) := hmass.summable.norm
  have leftH : HasSum (fun n : ℕ => pois b n * φ (a*n)) (∫ n, φ (a*n) ∂poissonMeasure b.toNNReal) := by
    simpa [pois,Function.comp_def,Real.toNNReal_of_nonneg hb'.le] using hasSum_integral_poissonMeasure hx
  have rightH : HasSum (fun n : ℕ => pois a n * φ (b*n)) (∫ n, φ (b*n) ∂poissonMeasure a.toNNReal) := by
    simpa [pois,Function.comp_def,Real.toNNReal_of_nonneg ha] using hasSum_integral_poissonMeasure hy
  rw [← leftH.tsum_eq, ← rightH.tsum_eq]
  calc
    _ ≤ _ := leftH.summable.tsum_le_tsum step (summable_norm_sum_mul_range_of_summable_norm normY hn).of_norm
    _ = _ := by rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm normY hn,hmass.tsum_eq,mul_one]
