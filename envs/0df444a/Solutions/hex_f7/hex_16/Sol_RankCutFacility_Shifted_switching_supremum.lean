-- Prove2me | solution 1 for RankCutFacility.Shifted.switching_supremum
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T15:34:12.065578+00:00
-- url     : https://prove2.me/submissions/08f260a4-c655-4bf5-9527-2d741d76c552

import Definitions.hex_73.hex_32.Def_RankCutFacility_Shifted_Analysis

noncomputable section
open scoped BigOperators

open RankCutFacility.Shifted Filter Topology
namespace Switching

lemma boundLog (a b : ℝ) (hb : 0 < b) (h : b ≤ a) :
    2 * ((a-b)/(a+b)) ≤ Real.log (a/b) := by
  have ha := hb.trans_le h
  have hp : 0 < a+b := by positivity
  have h0 : 0 ≤ (a-b)/(a+b) := div_nonneg (sub_nonneg.mpr h) hp.le
  have h1 : (a-b)/(a+b) < 1 := (div_lt_one hp).mpr (by linarith)
  have e := Real.sum_range_le_log_div h0 h1 1
  rw [show (1+(a-b)/(a+b))/(1-(a-b)/(a+b)) = a/b by
        apply (div_eq_div_iff (sub_pos.mpr h1).ne' hb.ne').mpr
        field_simp
        ring] at e
  simp at e
  linarith

lemma compare (h d a : ℝ) (hh : 1 ≤ h) (hd : 0 < d) (hd' : d ≤ 1/2)
    (ha : 5/8 ≤ a) (ha' : a < h+1) :
    d^2/(2*h+d) ≤ a^2/(2*(h+1)-a) := by
  calc
    _ ≤ (1/2)^2/(2*h+1/2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd')
        (show 0 ≤ 2*h*(1/2+d)+d/2 by nlinarith)]
    _ ≤ (5/8)^2/(2*(h+1)-5/8) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ ≤ _ := div_le_div₀ (sq_nonneg _) (by nlinarith) (by linarith) (by linarith)

lemma logBound (h d a : ℝ) (hh : 1 ≤ h) (hd : 0 < d) (hd' : d ≤ 1/2)
    (ha : 5/8 ≤ a) (ha' : a < h+1) :
    d+a ≤ h*Real.log ((h+d)/h) + (h+1)*Real.log ((h+1)/(h+1-a)) := by
  have e := boundLog (h+d) h (by linarith) (by linarith)
  have f := boundLog (h+1) (h+1-a) (by linarith) (by linarith)
  rw [add_sub_cancel_left, show h+d+h=2*h+d by ring] at e
  rw [sub_sub_cancel, show h+1+(h+1-a)=2*(h+1)-a by ring] at f
  have p := mul_le_mul_of_nonneg_left e (show 0 ≤ h by linarith)
  have q := mul_le_mul_of_nonneg_left f (show 0 ≤ h+1 by linarith)
  rw [show h*(2*(d/(2*h+d)))=d-d^2/(2*h+d) by
        have : 0 < 2*h+d := by linarith
        field_simp
        ring] at p
  rw [show (h+1)*(2*(a/(2*(h+1)-a)))=a+a^2/(2*(h+1)-a) by
        have hz : 2*(h+1)-a ≠ 0 := by linarith
        rw [sq, mul_div_assoc a a]
        linear_combination div_mul_cancel₀ a hz] at q
  linarith [compare h d a hh hd hd' ha ha']

lemma form (μ δ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    gamma μ δ n =
      ((1+δ/(n:ℝ))^n)⁻¹ * (1+ (-(1+μ-δ))/((n:ℝ)+1))^(n+1) / μ := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [show 1+δ/(n:ℝ) = (n+δ)/n by field_simp,
      show 1+ (-(1+μ-δ))/((n:ℝ)+1) = (n+δ-μ)/(n+1) by field_simp; ring,
      div_pow, inv_div, div_pow, gamma]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma pointwise (μ δ : ℝ) (hμ : (1:ℝ)/8 ≤ μ ∧ μ ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) (n : ℕ) (hn : 1 ≤ n) :
    gamma μ δ n ≤ Real.exp (-(1+μ))/μ := by
  let a := 1+μ-δ
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have ha : 5/8 ≤ a := by unfold a; linarith
  have ha' : a < (n:ℝ)+1 := by unfold a; linarith
  have hδ' := hδ.1
  have hp : 0 < (n:ℝ)+1-a := by linarith
  have e := logBound n δ a h hδ.1 hδ.2 ha ha'
  rw [form μ δ n hn]
  apply div_le_div_of_nonneg_right _ (by linarith)
  rw [show 1+δ/(n:ℝ) = (n+δ)/n by field_simp,
      show 1+ (-a)/((n:ℝ)+1) = (((n:ℝ)+1)/(n+1-a))⁻¹ by rw [inv_div]; field_simp; ring,
      inv_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
  push_cast
  linarith [show δ+a=1+μ by unfold a; ring]

end Switching
open Switching

theorem solution (μ δ : ℝ) (hμ : (1:ℝ)/8 ≤ μ ∧ μ ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    (gammaSet μ δ).Nonempty ∧ BddAbove (gammaSet μ δ) ∧
      sSup (gammaSet μ δ) = Real.exp (-(1+μ))/μ := by
  have ne : (gammaSet μ δ).Nonempty := ⟨_,1,le_rfl,rfl⟩
  have ub : ∀ z ∈ gammaSet μ δ, z ≤ Real.exp (-(1+μ))/μ := by
    rintro _ ⟨n,hn,rfl⟩
    exact pointwise μ δ hμ hδ n hn
  have bdd : BddAbove (gammaSet μ δ) := ⟨_,ub⟩
  refine ⟨ne,bdd,le_antisymm (csSup_le ne ub) ?_⟩
  have h₁ := (Real.tendsto_one_add_div_pow_exp δ).inv₀ (Real.exp_pos δ).ne'
  have h₂ := (Real.tendsto_one_add_div_pow_exp (-(1+μ-δ))).comp
    (tendsto_add_atTop_nat 1)
  have h := (h₁.mul h₂).div_const μ
  rw [← Real.exp_neg, ← Real.exp_add, show -δ + -(1+μ-δ) = -(1+μ) by ring] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply le_csSup bdd
  refine ⟨n,hn,?_⟩
  rw [form μ δ n hn]
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

end
