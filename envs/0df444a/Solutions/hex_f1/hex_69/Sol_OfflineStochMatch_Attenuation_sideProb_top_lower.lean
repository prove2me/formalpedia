-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.sideProb_top_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:51:52.466005+00:00
-- url     : https://prove2.me/submissions/bc6e6eff-92de-42b0-8124-29e01afd40a2

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum

namespace OfflineStochMatch.Attenuation.TopLowerAux

open OfflineStochMatch.Attenuation

/-- At `x = 1`: `e^{-z} ≤ 1 - z ã(z)` for both attenuations. -/
lemma kill_bound_one (aT : ℝ → ℝ) (haT : aT = expAtt (1/2) ∨ aT = linAtt (1/2))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : Real.exp (-z) ≤ 1 - z * aT z := by
  rcases haT with rfl | rfl
  · unfold expAtt
    set u := z / 2 with hu
    have hE := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u by positivity)
    have hEpos : 0 < Real.exp u := Real.exp_pos u
    have h1 : Real.exp (-z) = (Real.exp u)⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; rw [hu]; push_cast; ring
    have h2 : Real.exp (-(1 / 2 * z)) = (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; rw [hu]; ring
    rw [h1, h2]
    have key : 1 ≤ Real.exp u ^ 2 - z * Real.exp u := by
      have hq : 0 ≤ Real.exp u - (1 + u + u ^ 2 / 2) := by linarith
      have hz : z = 2 * u := by rw [hu]; ring
      rw [hz]
      nlinarith [mul_nonneg hq (show 0 ≤ Real.exp u + (1 + u + u ^ 2 / 2) - 2 * u by nlinarith),
        sq_nonneg u, sq_nonneg (u ^ 2)]
    have hinv : 0 < (Real.exp u)⁻¹ := inv_pos.2 hEpos
    rw [inv_pow]
    rw [show 1 - z * (Real.exp u)⁻¹ = (Real.exp u ^ 2 - z * Real.exp u) / Real.exp u ^ 2 by
      field_simp]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right key (by positivity)
  · unfold linAtt
    have hE := Real.sum_le_exp_of_nonneg hz0 4
    simp [Finset.sum_range_succ, Nat.factorial] at hE
    have hEpos : 0 < Real.exp z := Real.exp_pos z
    rw [Real.exp_neg]
    have hpos : 0 < 1 - z * (1 - 1 / 2 * z) := by nlinarith
    rw [inv_le_iff_one_le_mul₀ hEpos]
    nlinarith [mul_le_mul_of_nonneg_right hE hpos.le, pow_nonneg hz0 3, pow_nonneg hz0 4,
      pow_nonneg hz0 5]

/-- `e^{-xz} ≤ 1 - x z ã(z)` for `x, z ∈ [0,1]`. -/
lemma kill_bound (aT : ℝ → ℝ) (haT : aT = expAtt (1/2) ∨ aT = linAtt (1/2))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x * z)) ≤ 1 - x * z * aT z := by
  have h1 := kill_bound_one aT haT z hz0 hz1
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-z))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have : x * -z = -(x * z) := by ring
  rw [this] at hc
  nlinarith

theorem sideProb_top_lower_aux {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1/2) ∨ aT = linAtt (1/2)) (e : E) (r : V) (ht : t r = ⊤)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x * ∑ f ∈ otherIncident G e r, p f * y f)) ≤ sideProb G p t y aT e r x := by
  rw [sideProb_eq_sum]
  have hfil : (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r)
      = (otherIncident G e r).powerset := by
    apply Finset.filter_true_of_mem; intro F _; rw [ht]; exact le_top
  rw [hfil, ← Finset.prod_add, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
  intro f _
  have hz0 : 0 ≤ p f * y f := mul_nonneg (hp f).1 (hy f).1
  have hz1 : p f * y f ≤ 1 := by
    have := mul_le_mul (hp f).2 (hy f).2 (hy f).1 zero_le_one; linarith
  have hk := kill_bound aT haT (p f * y f) hz0 hz1 x hx0 hx1
  unfold attProb
  nlinarith [hk]

end OfflineStochMatch.Attenuation.TopLowerAux

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = OfflineStochMatch.Attenuation.expAtt (1/2) ∨ aT = OfflineStochMatch.Attenuation.linAtt (1/2))
    (e : E) (r : V) (ht : t r = ⊤)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x * ∑ f ∈ OfflineStochMatch.Attenuation.otherIncident G e r, p f * y f)) ≤
      OfflineStochMatch.Attenuation.sideProb G p t y aT e r x :=
  OfflineStochMatch.Attenuation.TopLowerAux.sideProb_top_lower_aux G p y t aT hp hy haT e r ht x hx0 hx1
