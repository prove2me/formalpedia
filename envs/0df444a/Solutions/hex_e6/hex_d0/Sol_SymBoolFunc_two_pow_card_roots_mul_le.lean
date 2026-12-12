-- Prove2me | solution 1 for SymBoolFunc.two_pow_card_roots_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:52.801656+00:00
-- url     : https://prove2.me/submissions/c3ec77ba-94b0-4530-902d-8fb03ad66c59

import Mathlib

section

theorem Multiset.norm_prod_map {α β : Type*} [SeminormedCommRing α] [NormOneClass α] [NormMulClass α] (s : Multiset β) (f : β → α) :
    ‖(s.map f).prod‖ = (s.map (‖f ·‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

end

section

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

/-- The maximum modulus principle for a polynomial on a closed disk. -/
theorem polynomial_norm_le_of_sphere (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) {z : ℂ} (hz : ‖z - z₀‖ ≤ ρ) :
    ‖p.eval z‖ ≤ B := by
  have hd : DiffContOnCl ℂ (fun w ↦ p.eval w) (ball z₀ ρ) :=
    (p.differentiable).diffContOnCl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · intro w hw
    rw [frontier_ball z₀ hρ.ne'] at hw
    exact hB w (by simpa [dist_eq_norm] using hw)
  · rw [closure_ball z₀ hρ.ne']
    simpa [dist_eq_norm] using hz

/-- Counting zeros: if `p ≠ 0` is bounded by `B` on `|z - z₀| = ρ` and has `k` zeros (with
multiplicity) in `|z - z₀| ≤ ρ/2`, then `2^k |p(z₀)| ≤ B`. -/
theorem two_pow_card_roots_mul_le__sol (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℝ} (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) :
    2 ^ (p.roots.filter fun a ↦ ‖a - z₀‖ ≤ ρ / 2).card * ‖p.eval z₀‖ ≤ B := by
  classical
  set s := p.roots.filter fun a ↦ ‖a - z₀‖ ≤ ρ / 2 with hs
  have hdvd : (s.map fun a ↦ X - C a).prod ∣ p :=
    (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le _ _))).trans
      (prod_multiset_X_sub_C_dvd p)
  obtain ⟨q, hq⟩ := hdvd
  let g : ℂ[X] := q * (s.map fun a ↦ C ((ρ : ℂ) ^ 2) - C (conj (a - z₀)) * (X - C z₀)).prod
  have hcirc : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖g.eval z‖ ≤ ρ ^ s.card * B := by
    intro z hz
    have hfac : ∀ a : ℂ, ‖(ρ : ℂ) ^ 2 - conj (a - z₀) * (z - z₀)‖ = ρ * ‖z - a‖ := by
      intro a
      have hρ2 : (ρ : ℂ) ^ 2 = (z - z₀) * conj (z - z₀) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; ring
      rw [hρ2, show (z - z₀) * conj (z - z₀) - conj (a - z₀) * (z - z₀) =
        (z - z₀) * conj (z - a) by rw [map_sub, map_sub, map_sub]; ring, norm_mul,
        Complex.norm_conj, hz]
    have hp' : p.eval z = (s.map fun a ↦ z - a).prod * q.eval z := by
      rw [hq, eval_mul, eval_multiset_prod, Multiset.map_map]; simp
    have hg : g.eval z = q.eval z *
        (s.map fun a ↦ (ρ : ℂ) ^ 2 - conj (a - z₀) * (z - z₀)).prod := by
      simp only [g, eval_mul, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
        eval_C, eval_X]
    rw [hg, norm_mul, Multiset.norm_prod_map]
    rw [show (s.map fun a ↦ ‖(ρ : ℂ) ^ 2 - conj (a - z₀) * (z - z₀)‖) = s.map fun a ↦ ρ * ‖z - a‖
      from Multiset.map_congr rfl fun a _ ↦ hfac a]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    have hpz := hB z hz
    rw [hp', norm_mul, Multiset.norm_prod_map] at hpz
    calc ‖q.eval z‖ * (ρ ^ s.card * (s.map fun a ↦ ‖z - a‖).prod)
        = ρ ^ s.card * ((s.map fun a ↦ ‖z - a‖).prod * ‖q.eval z‖) := by ring
      _ ≤ ρ ^ s.card * B := by gcongr
  have hcen := polynomial_norm_le_of_sphere g z₀ hρ hcirc (by rw [sub_self, norm_zero]; exact hρ.le)
  have hg0 : g.eval z₀ = q.eval z₀ * (ρ : ℂ) ^ (2 * s.card) := by
    simp only [g, eval_mul, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
      eval_C, eval_X, sub_self, mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate]
    ring
  rw [hg0, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hcen
  have hq0 : ‖q.eval z₀‖ * ρ ^ s.card ≤ B := by
    have hρk : 0 < ρ ^ s.card := by positivity
    have : ‖q.eval z₀‖ * ρ ^ s.card * ρ ^ s.card ≤ B * ρ ^ s.card := by
      rw [mul_assoc, ← pow_add, ← two_mul]; linarith
    exact le_of_mul_le_mul_right this hρk
  have hp0 : p.eval z₀ = (s.map fun a ↦ z₀ - a).prod * q.eval z₀ := by
    rw [hq, eval_mul, eval_multiset_prod, Multiset.map_map]; simp
  have hprod : (s.map fun a ↦ ‖z₀ - a‖).prod ≤ (ρ / 2) ^ s.card := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const']
    apply Multiset.prod_map_le_prod_map₀
    · intro a _; exact norm_nonneg _
    · intro a ha
      rw [norm_sub_rev]
      exact (Multiset.mem_filter.mp ha).2
  rw [hp0, norm_mul, Multiset.norm_prod_map]
  calc 2 ^ s.card * ((s.map fun a ↦ ‖z₀ - a‖).prod * ‖q.eval z₀‖)
      ≤ 2 ^ s.card * ((ρ / 2) ^ s.card * ‖q.eval z₀‖) := by gcongr
    _ = ‖q.eval z₀‖ * ρ ^ s.card := by rw [div_pow]; field_simp
    _ ≤ B := hq0

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.two_pow_card_roots_mul_le__sol := @SymBoolFunc.two_pow_card_roots_mul_le__sol
