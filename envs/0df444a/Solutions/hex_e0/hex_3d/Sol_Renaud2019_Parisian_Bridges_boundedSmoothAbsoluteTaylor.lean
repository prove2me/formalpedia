-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.boundedSmoothAbsoluteTaylor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:20.013087+00:00
-- url     : https://prove2.me/submissions/f291888b-c4d7-4b3a-9bae-b8d06fa4230f

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

private theorem smoothAbsTaylor (e : ℝ) (he : 0 < e) :
    let F (x : ℝ) := Real.sqrt (x^2+e^2)
    let G (x : ℝ) := x/F x
    ContDiff ℝ 2 F ∧ (∀ x, HasDerivAt F (G x) x ∧ |G x| ≤ 1) ∧
    (∀ x y, 0 ≤ F (x+y)-F x-G x*y) ∧
    (∀ y, |y|-e ≤ F y-F 0-G 0*y) := by
  let F (x : ℝ) := Real.sqrt (x^2+e^2)
  let G (x : ℝ) := x/F x
  have hp (x : ℝ) : 0 < x^2+e^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he)
  have hF (x : ℝ) : 0 < F x := Real.sqrt_pos.2 (hp x)
  have hFs (x : ℝ) : (F x)^2 = x^2+e^2 := Real.sq_sqrt (hp x).le
  have hFsup (x : ℝ) : |x| ≤ F x := by
    refine le_of_sq_le_sq ?_ (hF x).le
    rw [sq_abs,hFs]
    linarith [sq_nonneg e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => (hp x).ne')
  · intro x
    constructor
    · have hh : HasDerivAt (fun y : ℝ => y^2+e^2) (2*x) x := by
        simpa using ((hasDerivAt_id x).pow 2).add_const (e^2)
      have h := hh.sqrt (hp x).ne' 
      refine h.congr_deriv ?_
      dsimp [G,F]
      field_simp [(hF x).ne'] <;> ring
    · change |x/F x| ≤ 1
      rw [abs_div, abs_of_pos (hF x), div_le_iff₀ (hF x), one_mul]
      exact hFsup x
  · intro x y
    have Hs : (x*(x+y)+e^2)^2 ≤ (F x * F (x+y))^2 := by
      rw [mul_pow,hFs,hFs]
      nlinarith [sq_nonneg (e*y)]
    have H : x*(x+y)+e^2 ≤ F (x+y) * F x := by
      rw [mul_comm (F (x+y)) (F x)]
      exact le_of_sq_le_sq Hs (mul_nonneg (hF x).le (hF _).le)
    have hbound : (x*(x+y)+e^2)/F x ≤ F (x+y) := (div_le_iff₀ (hF x)).2 H
    have hcalc : F x + G x*y = (x*(x+y)+e^2)/F x := by
      dsimp only [G]
      field_simp [(hF x).ne'] <;> ring
      nlinarith [hFs x]
    linarith
  · intro y
    have hf0 : F 0 = e := by simp [F,Real.sqrt_sq he.le]
    have hg0 : G 0 = 0 := by simp [G]
    change |y|-e ≤ F y-F 0-G 0*y
    rw [hf0,hg0,zero_mul,sub_zero]
    linarith [hFsup y]

theorem solution (e : ℝ) (he : 0 < e) :
    let A (x : ℝ) := Real.sqrt (x^2+e^2)
    let F (x : ℝ) := A x/(1+A x)
    let G (x : ℝ) := (x/A x)/(1+A x)^2
    ContDiff ℝ 2 F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
    (∀ x, HasDerivAt F (G x) x ∧ |G x| ≤ 1) ∧
    (∀ x y, 0 ≤ F (x+y)-F x-G x*y+y^2) ∧
    (∀ y, |y| ≤ 1 → |y|/2-e ≤ F y-F 0-G 0*y+y^2) := by
  dsimp only
  let A (x : ℝ) := Real.sqrt (x^2+e^2)
  let H (x : ℝ) := x/A x
  let F (x : ℝ) := A x/(1+A x)
  let G (x : ℝ) := (x/A x)/(1+A x)^2
  obtain ⟨hA,hder,hR,hzero⟩ := smoothAbsTaylor e he
  have ha (x : ℝ) : 0 ≤ A x := Real.sqrt_nonneg _
  have hb (x : ℝ) : 0 < 1+A x := by linarith [ha x]
  have hc (x : ℝ) : 1 ≤ (1+A x)^2 := by nlinarith [ha x,sq_nonneg (A x)]
  have Hder (x : ℝ) : HasDerivAt A (H x) x := (hder x).1
  have Hbound (x : ℝ) : |H x| ≤ 1 := (hder x).2
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    refine ((Hder x).div ((Hder x).const_add 1) (hb x).ne').congr_deriv ?_
    dsimp only [G, H]
    have h : x/A x * (1+A x) - A x * (x/A x) = x/A x := by ring
    rw [h]
  have hLipA (x y : ℝ) : |A (x+y)-A x| ≤ |y| := by
    have H' := Convex.norm_image_sub_le_of_norm_deriv_le (f := A) (C := 1)
      (fun z hz => (Hder z).differentiableAt)
      (fun z hz => by rw [(Hder z).deriv,Real.norm_eq_abs]; exact Hbound z)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ x) (Set.mem_univ (x+y))
    simpa only [Real.norm_eq_abs,one_mul,add_sub_cancel_left] using H'
  have hR' (x y : ℝ) : 0 ≤ A (x+y)-A x-H x*y := hR x y
  have hAbs (y : ℝ) : |y| ≤ A y := by
    refine le_of_sq_le_sq ?_ (ha y)
    rw [sq_abs,show (A y)^2 = y^2+e^2 from
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith [sq_nonneg e]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact hA.div (contDiff_const.add hA) (fun y => (hb y).ne')
  · intro x
    change 0 ≤ A x/(1+A x) ∧ A x/(1+A x) ≤ 1
    exact ⟨div_nonneg (ha x) (hb x).le, (div_le_one (hb x)).2 (by linarith)⟩
  · intro x
    refine ⟨hF x,?_⟩
    change |H x/(1+A x)^2| ≤ 1
    rw [abs_div,abs_of_nonneg (sq_nonneg (1+A x)),div_le_one (sq_pos_of_pos (hb x))]
    exact (Hbound x).trans (hc x)
  · intro x y
    let u := A x
    let v := A (x+y)
    let K := (1+u)^2*(1+v)
    have hK : 1 ≤ K := by
      exact (mul_le_mul (hc x) (le_add_of_nonneg_right (ha _)) (by norm_num)
        (le_trans zero_le_one (hc x))).trans' (by norm_num : (1:ℝ) ≤ 1*1)
    have hKp : 0 < K := zero_lt_one.trans_le hK
    have hsq : (v-u)^2 ≤ y^2 := sq_le_sq.2 (hLipA x y)
    have hquot : (v-u)^2/K ≤ y^2 := by
      apply (div_le_iff₀ hKp).2
      exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hK)
    have hnon : 0 ≤ (v-u-H x*y)/(1+u)^2 := div_nonneg (hR' x y) (sq_nonneg _)
    change 0 ≤ v/(1+v)-u/(1+u)-(H x/(1+u)^2)*y+y^2
    have E : v/(1+v)-u/(1+u)-(H x/(1+u)^2)*y =
        (v-u-H x*y)/(1+u)^2-(v-u)^2/K := by
      dsimp only [K]
      field_simp [show 1+u ≠ 0 from (hb x).ne', show 1+v ≠ 0 from (hb (x+y)).ne']
      ring
    rw [E]
    linarith
  · intro y hy
    change |y|/2-e ≤ F y-F 0-G 0*y+y^2
    have hA0 : A 0 = e := by simp [A,Real.sqrt_sq he.le]
    have hF0 : F 0 ≤ e := by
      change A 0/(1+A 0) ≤ e
      rw [hA0]
      exact (div_le_iff₀ (by linarith : 0<1+e)).2 (by nlinarith)
    have hG0 : G 0 = 0 := by simp [G]
    have hy' : |y|/2 ≤ F y := by
      change |y|/2 ≤ A y/(1+A y)
      apply (le_div_iff₀ (hb y)).2
      have hh := mul_le_mul_of_nonneg_right hy (ha y)
      nlinarith [hAbs y]
    rw [hG0,zero_mul,sub_zero]
    linarith [sq_nonneg y]
