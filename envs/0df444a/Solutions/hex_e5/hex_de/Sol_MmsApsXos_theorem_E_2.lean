-- Prove2me | solution 1 for MmsApsXos.theorem_E_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:40.149935+00:00
-- url     : https://prove2.me/submissions/5569b843-fc42-4f94-8b11-6b67009599a3

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private lemma barrier {α ε r b : ℝ} {n k : ℕ} (hn : 0 < n) (ha : α < 1)
    (hs : 0 ≤ ε + α) (hr : ε + α ≤ r) (hr0 : 0 < r) (hb : r ≤ b)
    (ht : (k:ℝ) * ((1-α)/(2*n)) ≤ (b-(ε+α)*log b) - (r-(ε+α)*log r)) :
    r ≤ gammaE α n b ε k := by
  let L := fun x => x - (ε+α)*log x
  let c := (1-α)/(2*n)
  have hc : 0 < c := by positivity [c,sub_pos.mpr ha]
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaE α n b ε (j+1) ∧
      L b - L (gammaE α n b ε (j+1)) ≤ (j:ℝ)*c := by
    induction j with
    | zero => simpa [gammaE] using hb
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaE α n b ε (j+1)
      have hx0 : 0 < x := hr0.trans_le hx
      have ht' : ((j:ℝ)+2)*c ≤ L b-L r := by
        have hj' : (j:ℝ)+1+1 ≤ (k:ℝ) := by exact_mod_cast hj
        have hxk : (j:ℝ)+2 ≤ (k:ℝ) := by linarith
        exact (mul_le_mul_of_nonneg_right hxk hc.le).trans ht
      have hxgt : ε+α < x := by
        by_contra! h
        have he : x = r := le_antisymm (h.trans hr) hx
        change L b - L x ≤ _ at hL
        rw [he] at hL
        linarith
      let y := (1 - (1-α)/(2*(x-ε-α)*n))*x
      have hstep : (1-(ε+α)/x)*(x-y) = c := by
        dsimp [y,c]
        have hne : x-ε-α ≠ 0 := by linarith
        field_simp
        ring
      have hfac : 0 < 1-(ε+α)/x := sub_pos.mpr ((div_lt_one hx0).mpr hxgt)
      have hyr : r ≤ y := by
        by_contra! hy
        have htan := tangent hs hx0 hr0
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hfac
        change L b - L x ≤ _ at hL
        change L x - L r ≤ _ at htan
        linarith
      have htan := tangent hs hx0 (hr0.trans_le hyr)
      change L x - L y ≤ _ at htan
      change L b - L x ≤ _ at hL
      change r ≤ y ∧ L b - L y ≤ ((j+1:ℕ):ℝ)*c
      refine ⟨hyr,?_⟩
      push_cast
      linarith
  cases k with
  | zero => exact hb
  | succ k => exact (hi k le_rfl).1

theorem solution (α ε ρ β : ℝ) (hα0 : 0 < α) (hα : α ≤ 3 / 11) (hε : 0 < ε)
    (hρ1 : α + ε ≤ ρ) (hρ2 : ρ < 1) (hβ : α + ε ≤ β) (hρβ : ρ ≤ β) (n n0 d : ℕ)
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h7 : (n0 : ℝ) / n + d * (1 - ρ / β) / n + 2 * (1 - ρ / β) / ((ρ / β) * (ρ * d / β + 1)) +
        2 * (β - ε - α) / (d * (1 - α)) ≤
      2 * (β - ρ + (α + ε) * Real.log (ρ / β)) / (1 - α)) :
    ρ ≤ gammaE α n β ε n0 := by
  have hn : 0 < n := by omega
  have ha : 0 < 1 - α := by linarith
  have hr : 0 < ρ := by linarith
  have hb : 0 < β := by linarith
  have hrat : 0 ≤ 1 - ρ/β := sub_nonneg.mpr ((div_le_one hb).mpr hρβ)
  have hnum : 0 ≤ β - ε - α := by linarith
  have h : (n0:ℝ)/n ≤ 2*(β-ρ+(α+ε)*log (ρ/β))/(1-α) := by
    apply le_trans _ h7
    have h₁ : 0 ≤ (d:ℝ)*(1-ρ/β)/n := by positivity
    have h₂ : 0 ≤ 2*(1-ρ/β)/((ρ/β)*(ρ*d/β+1)) := by positivity
    have h₃ : 0 ≤ 2*(β-ε-α)/(d*(1-α)) := by positivity
    linarith
  apply barrier hn (by linarith) (by linarith) (by linarith) hr hρβ
  rw [log_div hr.ne' hb.ne'] at h
  have := (le_div_iff₀ ha).mp h
  convert (show ((n0:ℝ)/n * (1-α))/2 ≤ _ from (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith : (n0:ℝ)/n * (1-α) ≤ (β-ρ+(α+ε)*(log ρ-log β))*2)) using 1 <;> ring
