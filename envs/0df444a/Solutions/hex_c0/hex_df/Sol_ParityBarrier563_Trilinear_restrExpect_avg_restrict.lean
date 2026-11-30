-- Prove2me | solution 1 for ParityBarrier563.Trilinear.restrExpect_avg_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:49.616794+00:00
-- url     : https://prove2.me/submissions/aae7ab2d-cd7e-49d1-bec3-6b0a6681abba

import Mathlib
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

namespace ParityBarrier563.Trilinear.INFAux

open ParityBarrier563.Trilinear

noncomputable def wp (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

lemma weight_eq {V : Type} [Fintype V] (p : ℝ) (ρ : Restriction V) :
    restrictionWeight p ρ = ∏ v, wp p (ρ v) := by
  unfold restrictionWeight
  congr 1

lemma fill_none {V : Type} {ρ : Restriction V} {z : Live ρ → Bool} {v : V} (h : ρ v = none) :
    fill ρ z v = z ⟨v, h⟩ := by
  unfold fill
  split
  · rfl
  · rename_i c h'; rw [h] at h'; cases h'

lemma fill_some {V : Type} {ρ : Restriction V} {z : Live ρ → Bool} {v : V} {c : Bool}
    (h : ρ v = some c) : fill ρ z v = c := by
  unfold fill
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i c' h'; rw [h] at h'; cases h'; rfl

lemma sum_fill {V : Type} [Fintype V] [DecidableEq V] (ρ : Restriction V) (F : (V → Bool) → ℝ) :
    ∑ z : Live ρ → Bool, F (fill ρ z) =
      ∑ x : V → Bool, if (∀ v c, ρ v = some c → x v = c) then F x else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fill ρ) (fun x u => x u.1)
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v c h; exact fill_some h
  · intro x _; exact Finset.mem_univ _
  · intro z _
    funext u
    exact fill_none u.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext v
    rcases h : ρ v with _ | c
    · rw [fill_none h]
    · rw [fill_some h, hx v c h]
  · intro z _; rfl

lemma card_live_fun {V : Type} [Fintype V] [DecidableEq V] (ρ : Restriction V) :
    ((Fintype.card (Live ρ → Bool) : ℕ) : ℝ)⁻¹ = ∏ v, (if ρ v = none then (1/2 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  push_cast
  rw [one_div, inv_pow]

end ParityBarrier563.Trilinear.INFAux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.INFAux in
theorem solution (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (ψ : RealFn V) :
    restrExpect p (fun ρ : Restriction V => avg (restrict ρ ψ)) = avg ψ := by
  classical
  let h : V → Bool → Option Bool → ℝ := fun v xv o =>
    match o with
    | none => p / 2
    | some c => if xv = c then (1 - p) / 2 else 0
  have key : ∀ (x : V → Bool) (ρ : Restriction V),
      restrictionWeight p ρ * ((Fintype.card (Live ρ → Bool) : ℝ)⁻¹ *
        (if (∀ v c, ρ v = some c → x v = c) then ψ x else 0)) =
      ψ x * ∏ v, h v (x v) (ρ v) := by
    intro x ρ
    rw [weight_eq, card_live_fun]
    split_ifs with hc
    · rw [← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      rcases hv : ρ v with _ | c
      · simp [h, wp]; ring
      · simp [h, wp, hc v c hv]
    · push Not at hc
      obtain ⟨v, c, hv, hne⟩ := hc
      rw [mul_zero, mul_zero, Finset.prod_eq_zero (Finset.mem_univ v)]
      · ring
      · simp [h, hv, hne]
  have hsum : ∀ (x : V → Bool), ∑ ρ : Restriction V, ∏ v, h v (x v) (ρ v) = ∏ _v : V, (1/2 : ℝ) := by
    intro x
    rw [← Fintype.prod_sum (fun v o => h v (x v) o)]
    congr 1; funext v
    rw [Fintype.sum_option, Fintype.sum_bool]
    cases x v <;> simp [h] <;> ring
  unfold restrExpect avg restrict
  simp_rw [div_eq_inv_mul, sum_fill, Finset.mul_sum, key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hsum]
  rw [Finset.prod_const, Finset.card_univ, ← Finset.sum_mul, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [one_div, inv_pow, mul_comm]
