-- Prove2me | solution 1 for HuKim2026AlternatingSum.abel_sum
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:12:28.37704+00:00
-- url     : https://prove2.me/submissions/1edb0246-f110-46b2-a1b0-2a182f439ab5

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_f0.hex_f7.Thm_HuKim2026AlternatingSum_eps_zero_eq_Lam
import Theorems.hex_6c.hex_eb.Thm_HuKim2026AlternatingSum_Lam_shift_add
import Mathlib

open Polynomial Filter Topology HuKim2026AlternatingSum

namespace HuKimAbelSumAux

theorem shift_eq_taylor (f : ℚ[X]) : shift f = taylor 1 f := by
  rw [taylor_apply, map_one]; rfl

theorem delta_zero : delta 0 = 0 := by
  simp [delta, shift]

theorem natDegree_delta_lt (f : ℚ[X]) (hf : delta f ≠ 0) :
    (delta f).natDegree < f.natDegree := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf delta_zero
  have hs0 : shift f ≠ 0 := by
    intro h
    apply hf0
    have := degree_taylor f 1
    rw [← shift_eq_taylor, h, degree_zero] at this
    exact degree_eq_bot.mp this.symm
  have hdeg : (shift f).degree = f.degree := by
    rw [shift_eq_taylor]; exact degree_taylor f 1
  have hlc : (shift f).leadingCoeff = f.leadingCoeff := by
    rw [shift_eq_taylor]; exact leadingCoeff_taylor (r := (1 : ℚ)) (f := f)
  have h := degree_sub_lt_left hdeg hs0 hlc
  rw [hdeg] at h
  exact natDegree_lt_natDegree hf h

theorem eps_add (a : ℚ) (p q : ℚ[X]) : eps a (p + q) = eps a p + eps a q := by
  unfold eps
  exact Polynomial.sum_add_index p q _ (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _)

theorem Lam_add (p q : ℚ[X]) : Lam (p + q) = Lam p + Lam q := by
  rw [← eps_zero_eq_Lam]
  exact eps_add 0 p q

theorem Lam_zero : Lam 0 = 0 := by
  rw [← eps_zero_eq_Lam]
  unfold eps
  exact Polynomial.sum_zero_index _

theorem Lam_rec (f : ℚ[X]) : Lam f = f.eval 0 - Lam (delta f) / 2 := by
  have h1 := Lam_shift_add f
  have h2 : shift f = delta f + f := by unfold delta; ring
  rw [h2, Lam_add] at h1
  linarith

theorem summ (h : ℚ[X]) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Summable fun k : ℕ => (-1 : ℝ) ^ k * ((h.eval (k : ℚ) : ℚ) : ℝ) * z ^ k := by
  have hnorm : ‖(-z : ℝ)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr fun k => ?_
    rw [eval_add]; push_cast; ring
  | monomial n c =>
    have hs := (summable_pow_mul_geometric_of_norm_lt_one n hnorm).mul_left (c : ℝ)
    refine hs.congr fun k => ?_
    rw [eval_monomial, neg_pow]; push_cast; ring

theorem damped_zero (z : ℝ) : damped 0 z = 0 := by
  unfold damped
  simp

theorem damped_rec (h : ℚ[X]) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (1 + z) * damped h z = ((h.eval 0 : ℚ) : ℝ) - z * damped (delta h) z := by
  have hs := (summ h z hz0 hz1).hasSum
  have hsd := (summ (delta h) z hz0 hz1).hasSum
  have hs1 := (hasSum_nat_add_iff' 1).mpr hs
  have hcomb := hs1.neg.sub (hs.mul_left z)
  have hd := hsd.mul_left z
  have hfun : (fun k : ℕ => z * ((-1 : ℝ) ^ k * (((delta h).eval (k : ℚ) : ℚ) : ℝ) * z ^ k)) =
      fun k : ℕ => -((-1 : ℝ) ^ (k + 1) * ((h.eval ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) * z ^ (k + 1)) -
        z * ((-1 : ℝ) ^ k * ((h.eval (k : ℚ) : ℚ) : ℝ) * z ^ k) := by
    funext k
    have : (delta h).eval (k : ℚ) = h.eval ((k + 1 : ℕ) : ℚ) - h.eval (k : ℚ) := by
      unfold delta shift
      simp
    rw [this]
    push_cast
    ring
  rw [hfun] at hd
  have huniq := hd.unique hcomb
  have h0 : (∑' k : ℕ, (-1 : ℝ) ^ k * ((h.eval (k : ℚ) : ℚ) : ℝ) * z ^ k) = damped h z := rfl
  have hd0 : (∑' k : ℕ, (-1 : ℝ) ^ k * (((delta h).eval (k : ℚ) : ℚ) : ℝ) * z ^ k)
      = damped (delta h) z := rfl
  rw [h0, hd0] at huniq
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, one_mul, mul_one] at huniq
  linarith

theorem abel_aux : ∀ (d : ℕ) (f : ℚ[X]), f.natDegree < d →
    Tendsto (damped f) (𝓝[Set.Ioo 0 1] 1) (𝓝 (((Lam f : ℚ) : ℝ) / 2)) := by
  intro d
  induction d with
  | zero => intro f hf; exact absurd hf (Nat.not_lt_zero _)
  | succ d ih =>
    intro f hf
    have hdelta : Tendsto (damped (delta f)) (𝓝[Set.Ioo 0 1] 1)
        (𝓝 (((Lam (delta f) : ℚ) : ℝ) / 2)) := by
      by_cases h0 : delta f = 0
      · rw [h0, Lam_zero]
        have : damped 0 = fun _ => (0 : ℝ) := funext damped_zero
        rw [this]
        simp
      · exact ih _ (by have := natDegree_delta_lt f h0; omega)
    have hz : Tendsto (fun z : ℝ => z) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hnum : Tendsto (fun z : ℝ => ((f.eval 0 : ℚ) : ℝ) - z * damped (delta f) z)
        (𝓝[Set.Ioo 0 1] 1) (𝓝 (((f.eval 0 : ℚ) : ℝ) - 1 * (((Lam (delta f) : ℚ) : ℝ) / 2))) :=
      tendsto_const_nhds.sub (hz.mul hdelta)
    have hden : Tendsto (fun z : ℝ => 1 + z) (𝓝[Set.Ioo 0 1] 1) (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hz
    have hquot := hnum.div hden (by norm_num)
    have hval : (((f.eval 0 : ℚ) : ℝ) - 1 * (((Lam (delta f) : ℚ) : ℝ) / 2)) / (1 + 1)
        = ((Lam f : ℚ) : ℝ) / 2 := by
      rw [Lam_rec f]
      push_cast
      ring
    rw [hval] at hquot
    refine hquot.congr' ?_
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    have hrec := damped_rec f z hz.1 hz.2
    have hpos : (1 + z) ≠ 0 := by have := hz.1; positivity
    simp only [Pi.div_apply]
    rw [← hrec]
    field_simp

end HuKimAbelSumAux

open HuKimAbelSumAux

theorem solution (f : ℚ[X]) : IsAbelSum f (((Lam f : ℚ) : ℝ) / 2) :=
  ⟨fun z hz0 hz1 => summ f z hz0 hz1, abel_aux _ f (Nat.lt_succ_self _)⟩
