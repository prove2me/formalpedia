-- Prove2me | solution 1 for RoulletRioul2026.lem_cosine
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T01:37:04.079204+00:00
-- url     : https://prove2.me/submissions/687f376d-6e44-4e9f-bb55-00351ff6ccbb

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set RoulletRioul2026
noncomputable section
namespace Ternary

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [e]
  simp [show (1 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 3) ≠ 2 by decide, add_assoc]

lemma vals (a t : ℝ) :
    cosPert a t 0 = a * cos t ∧
    cosPert a t 1 = -(a * cos t)/2 - √3 / 2 * (a * sin t) ∧
    cosPert a t 2 = -(a * cos t)/2 + √3 / 2 * (a * sin t) := by
  have v : (2 : ZMod 3).val = 2 := by decide
  have c : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  simp only [cosPert, ZMod.val_zero, ZMod.val_one, v, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, zero_div, zero_add, mul_one]
  refine ⟨trivial, ?_, ?_⟩
  · rw [cos_add, c, s]; ring
  · rw [show 2 * π * 2 / 3 = 2 * π - 2 * π / 3 by ring, cos_add, cos_two_pi_sub,
        sin_two_pi_sub, c, s]
    ring

lemma polar (x y : ℝ) (hne : x = 0 → y = 0 → False) :
    ∃ a t : ℝ, 0 < a ∧ t ∈ Ico 0 (2 * π) ∧ a * cos t = x ∧ a * sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have hz : z ≠ 0 := fun h => hne (congrArg Complex.re h) (congrArg Complex.im h)
  have hc : ‖z‖ * cos z.arg = x := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = y := Complex.norm_mul_sin_arg z
  by_cases h : 0 ≤ z.arg
  · exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, ⟨h, by linarith [Complex.arg_le_pi z, pi_pos]⟩,hc,hs⟩
  · refine ⟨‖z‖, z.arg + 2 * π, norm_pos_iff.mpr hz, ⟨by linarith [Complex.neg_pi_lt_arg z, pi_pos], by linarith⟩, ?_, ?_⟩
    · rwa [cos_add_two_pi]
    · rwa [sin_add_two_pi]

lemma uniq {a b t u : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ico 0 (2 * π))
    (hu : u ∈ Ico 0 (2 * π)) (he : cosPert a t = cosPert b u) : (a,t) = (b,u) := by
  have x := congrFun he 0
  have y := congrFun he 1
  rw [(vals a t).1,(vals b u).1] at x
  rw [(vals a t).2.1,(vals b u).2.1,x] at y
  have w : a * sin t = b * sin u :=
    mul_left_cancel₀ (show √3 / 2 ≠ 0 by positivity) (by linarith)
  have norm : ∀ r v : ℝ, (r*cos v)^2 + (r*sin v)^2 = r^2 := by
    intro r v
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have e := norm a t
  rw [x,w,norm] at e
  have ab : a = b := by nlinarith
  subst b
  have hc := mul_left_cancel₀ ha.ne' x
  have hs := mul_left_cancel₀ ha.ne' w
  have h : cos (t-u) = 1 := by
    rw [cos_sub,hc,hs,← sq,← sq,cos_sq_add_sin_sq]
  have d := (cos_eq_one_iff_of_lt_of_lt (x := t-u)
    (by linarith [ht.1,hu.2]) (by linarith [ht.2,hu.1])).mp h
  rw [sub_eq_zero.mp d]

end Ternary
open Ternary

theorem solution (ε : ZMod 3 → ℝ) (hsum : ∑ j, ε j = 0) (hne : ε ≠ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ico 0 (2 * π) ∧ ε = cosPert p.1 p.2 := by
  rw [sum3] at hsum
  have hs : 0 < √3 := by positivity
  have cases3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  obtain ⟨a,t,ha,ht,hx,hy⟩ := polar (ε 0) ((ε 2 - ε 1) / √3) (by
    intro hz h
    have e := (div_eq_zero_iff.mp h).resolve_right hs.ne'
    apply hne
    funext j
    rcases cases3 j with rfl|rfl|rfl <;> simp only [Pi.zero_apply] <;> linarith)
  have he : ε = cosPert a t := by
    have hh := (eq_div_iff hs.ne').mp hy
    funext j
    rcases cases3 j with rfl|rfl|rfl
    · rw [(vals a t).1,hx]
    · rw [(vals a t).2.1,hx]; linarith
    · rw [(vals a t).2.2,hx]; linarith
  refine ⟨(a,t), ⟨ha,ht,he⟩, ?_⟩
  rintro ⟨b,u⟩ ⟨hb,hu,hb'⟩
  exact uniq hb ha hu ht (hb'.symm.trans he)

end
