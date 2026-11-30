-- Prove2me | solution 1 for AMPLowDeg.RankOne.ccum_rep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:12:45.191483+00:00
-- url     : https://prove2.me/submissions/28603adc-1c2b-4421-97bc-193955075292

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FC
open AMPLowDeg.RankOne

lemma quad_le (b y s : ℝ) (hs : 0 < s) : b * y - s * y ^ 2 / 2 ≤ b ^ 2 / (2 * s) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (b - s * y)]

lemma integrable_exp (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    Integrable (fun x : ℝ => Real.exp (h * x - s * x ^ 2 / 2)) π := by
  refine Integrable.mono' (integrable_const (Real.exp (h ^ 2 / (2 * s))))
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (quad_le h x s hs)

lemma post_prob (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    IsProbabilityMeasure (post π s h) := by
  show IsProbabilityMeasure (π.tilted (fun x => h * x - s * x ^ 2 / 2))
  exact isProbabilityMeasure_tilted (integrable_exp π s hs h)

lemma pi_moment (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (n : ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i) := by
  have : ∀ i, IsProbabilityMeasure (post π s (h i)) := fun i => post_prob π s hs (h i)
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ k i)

/-- exponent of `θ_i` in the variable `j` -/
def cc {n : ℕ} (r : Fin n) (α : Edge n → ℕ) : CumIdx α → Fin n → ℕ
  | none => fun i => if r = i then 1 else 0
  | some ⟨e, _⟩ => fun i => incid e i

lemma occ_eq {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α)) (i : Fin n) :
    occ r α A i = ∑ j ∈ A, cc r α j i := by
  unfold occ
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with _ | ⟨e, m⟩ <;> rfl

lemma cumVars_eq {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (j : CumIdx α) (θ : Fin n → ℝ) :
    cumVars r α j θ = ∏ i, θ i ^ cc r α j i := by
  rcases j with _ | ⟨e, m⟩
  · simp [cumVars, cc, pow_ite]
  · have e1 : ∀ a : Fin n, ∏ i, θ i ^ (if a = i then 1 else 0) = θ a := by
      intro a; simp [pow_ite]
    show θ e.1.1 * θ e.1.2 = ∏ i, θ i ^ ((if e.1.1 = i then 1 else 0) + (if e.1.2 = i then 1 else 0))
    simp_rw [pow_add, Finset.prod_mul_distrib, e1]

lemma block {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α)) (θ : Fin n → ℝ) :
    ∏ j ∈ A, cumVars r α j θ = ∏ i, θ i ^ occ r α A i := by
  simp_rw [occ_eq, ← Finset.prod_pow_eq_pow_sum, cumVars_eq]
  exact Finset.prod_comm

theorem ccum_main (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r α h = CcumD π s r α 0 h := by
  unfold Ccum cum CcumD
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  simp only [Pi.zero_apply, iteratedDeriv_zero]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun A _ => ?_
  simp_rw [block]
  exact pi_moment π s hs n (fun i => occ r α A i) h

end AMPLD_FC

open AMPLowDeg.RankOne

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (n : ℕ) (s : ℝ) (hs : 0 < s)
    (r : Fin n) (α : Edge n → ℕ) (h : Fin n → ℝ) :
    Ccum π s r α h = CcumD π s r α 0 h :=
  AMPLD_FC.ccum_main π n s hs r α h
