-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_scale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:26.401747+00:00
-- url     : https://prove2.me/submissions/76aeff4c-a61d-423b-921f-5fed39d0ee9b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ed.hex_68.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_variable_scale

namespace WNoisy

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

theorem sqrt_wsum_add_le {J : Type} [Fintype J] (f h w : J → ℝ) (hw : ∀ j, 0 < w j) :
    Real.sqrt (∑ j, (f j + h j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, f j ^ 2 / w j) + Real.sqrt (∑ j, h j ^ 2 / w j) := by
  have e : ∀ u : J → ℝ, ∑ j, u j ^ 2 / w j = ∑ j, (u j / Real.sqrt (w j)) ^ 2 := fun u =>
    Finset.sum_congr rfl fun j _ => by rw [div_pow, Real.sq_sqrt (hw j).le]
  rw [e (fun j => f j + h j), e f, e h]
  calc Real.sqrt (∑ j, ((f j + h j) / Real.sqrt (w j)) ^ 2)
      = Real.sqrt (∑ j, (f j / Real.sqrt (w j) + h j / Real.sqrt (w j)) ^ 2) := by
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [add_div]
    _ ≤ _ := sqrt_sum_add_le _ _

end WNoisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j)))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
      ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, w j * (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  set a : ℕ → ℝ := fun k => α k * ν k with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (hα k).le (Real.sqrt_nonneg _)
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / w j with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  set nx : ℕ → J → ℝ := fun k j =>
    min (hi j) (max (lo j) (lam k j + α k * w j * (Gt j (xs (lam k)) - B j))) with hnx
  -- noiseless step: Fejér decrease in the weighted norm
  have fej : ∀ k, ∑ j, (nx k j - ls j) ^ 2 / w j ≤ D k - α k * μ * E k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j)
        (l' j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    exact (section_7_price_corridor_separate_steps_variable_scale N τ μ hμ hsm g B w hw
      (fun _ => α k) (fun _ => hα k) (fun _ => hαC k) xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown
      lam' (fun j => hnn k j) (fun n j => rfl)).1 0
  -- noisy step
  have pert : ∀ k, Real.sqrt (D (k + 1)) ≤ Real.sqrt (∑ j, (nx k j - ls j) ^ 2 / w j) + a k := by
    intro k
    have hsplit : D (k + 1) = ∑ j, ((nx k j - ls j) + (lam (k + 1) j - nx k j)) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by ring_nf
    rw [hsplit]
    refine (WNoisy.sqrt_wsum_add_le _ _ w hw).trans (add_le_add_right ?_ _)
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 / w j ≤
        α k ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
      intro j
      rw [hstep k j]
      have h := hclamp j (lam k j + α k * w j * (obs k j - B j))
        (lam k j + α k * w j * (Gt j (xs (lam k)) - B j))
      have heq : lam k j + α k * w j * (obs k j - B j) -
          (lam k j + α k * w j * (Gt j (xs (lam k)) - B j)) =
          α k * w j * (obs k j - Gt j (xs (lam k))) := by ring
      rw [heq] at h
      have hsq : (min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))) - nx k j) ^ 2 ≤
          (α k * w j * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
        calc (min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))) - nx k j) ^ 2
            = |min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))) - nx k j| ^ 2 := (sq_abs _).symm
          _ ≤ |α k * w j * (obs k j - Gt j (xs (lam k)))| ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = _ := sq_abs _
      rw [div_le_iff₀ (hw j)]
      calc (min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))) - nx k j) ^ 2
          ≤ (α k * w j * (obs k j - Gt j (xs (lam k)))) ^ 2 := hsq
        _ = α k ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2) * w j := by ring
    calc Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2 / w j)
        ≤ Real.sqrt (∑ j, α k ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2)) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = a k := by
          simp only [ha, hν, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg (α k)), Real.sqrt_sq (hα k).le]
  have hA : ∀ k, Real.sqrt (∑ j, (nx k j - ls j) ^ 2 / w j) ≤ Real.sqrt (D k) := fun k =>
    Real.sqrt_le_sqrt (by linarith [fej k, mul_nonneg (mul_nonneg (hα k).le hμ.le) (hE0 k)])
  set r := Real.sqrt (D 0) with hr
  have hbound : ∀ n, Real.sqrt (D n) ≤ r + ∑ k ∈ Finset.range n, a k := by
    intro n
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [pert n, hA n]
  exact hbound
