-- Prove2me | solution 1 for Hadamard2396.exists_matrix_of_cyclic_legendre_pair
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:37:46.250424+00:00
-- url     : https://prove2.me/submissions/4a33ccee-0015-4771-9c80-9e56db849bf0

import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The two-circulant construction of Fletcher, Gysin and Seberry, in the form
of Egan et al., arXiv:2610.27175, Theorem 4, specialized to length 1197. -/
set_option maxRecDepth 8192

open scoped BigOperators

namespace CyclicPair2396

private abbrev G := Fin 1197
private abbrev Ix := (Unit ⊕ Unit) ⊕ (G ⊕ G)
private abbrev Sign (z : ℤ) := z = 1 ∨ z = -1

private def total (f : G → ℤ) := ∑ i, f i
private def corr (f : G → ℤ) (s : G) := ∑ i, f i * f (i + s)

private theorem shift_sum (f : G → ℤ) (s : G) :
    (∑ y : G, f (y + s)) = total f :=
  Equiv.sum_comp (Equiv.addRight s) f

private theorem reflect_sum (f : G → ℤ) (s : G) :
    (∑ y : G, f (s - y)) = total f :=
  Equiv.sum_comp (Equiv.subLeft s) f

private theorem sum_corr (f : G → ℤ) : (∑ s, corr f s) = total f * total f := by
  unfold corr
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (i : G) : (∑ s : G, f (i + s)) = total f := Equiv.sum_comp (Equiv.addLeft i) f
  simp_rw [h]
  exact (Finset.sum_mul ..).symm

private theorem sq_sign {z : ℤ} (h : Sign z) : z * z = 1 := by
  rcases h with h | h <;> rw [h] <;> decide

private theorem signs_of_squares {u v : ℤ} (h : u*u + v*v = 2) : Sign u ∧ Sign v := by
  have bound (x y : ℤ) (hh : x*x + y*y = 2) : -1 ≤ x ∧ x ≤ 1 := by
    constructor
    · by_contra! hx
      have : x ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -2-x by omega) (show 0 ≤ 2-x by omega), sq_nonneg y]
    · by_contra! hx
      have : 2 ≤ x := by omega
      nlinarith [mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x+2 by omega), sq_nonneg y]
  obtain ⟨hu, hu'⟩ := bound u v h
  obtain ⟨hv, hv'⟩ := bound v u (by linarith)
  have uCases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  have vCases : v = -1 ∨ v = 0 ∨ v = 1 := by omega
  rcases uCases with rfl | rfl | rfl <;> rcases vCases with rfl | rfl | rfl <;> norm_num [Sign] at *

private theorem combined (a b : G → ℤ) (ha : ∀ i, Sign (a i)) (hb : ∀ i, Sign (b i))
    (hc : ∀ s : G, s ≠ 0 → (∑ i, (a i * a (i+s) + b i * b (i+s))) = -2) (s : G) :
    corr a s + corr b s = (if s = 0 then 2396 else 0) - 2 := by
  by_cases hs : s = 0
  · subst s
    simp [corr, sq_sign (ha _), sq_sign (hb _), G]
  · simpa [corr, Finset.sum_add_distrib, hs] using hc s hs

private theorem total_signs (a b : G → ℤ)
    (hc : ∀ s, corr a s + corr b s = (if s = 0 then 2396 else 0) - 2) :
    Sign (total a) ∧ Sign (total b) := by
  apply signs_of_squares
  calc
    total a * total a + total b * total b = ∑ s, (corr a s + corr b s) := by
      rw [Finset.sum_add_distrib, sum_corr, sum_corr]
    _ = ∑ s : G, ((if s = 0 then (2396 : ℤ) else 0) - 2) := Finset.sum_congr rfl fun i _ => hc i
    _ = 2 := by simp [Finset.sum_sub_distrib, G]

private theorem same_forward (f : G → ℤ) (x z : G) :
    (∑ y : G, f (y-x) * f (y-z)) = corr f (x-z) := by
  have h := Equiv.sum_comp (Equiv.addRight (-x)) (fun i : G => f i * f (i + (x-z)))
  change (∑ y, f (y + -x) * f ((y + -x) + (x-z))) = _ at h
  have cancel (y : G) : (y + -x) + (x-z) = y-z := by abel
  simp only [cancel] at h
  simpa only [sub_eq_add_neg, corr] using h

private theorem same_backward (f : G → ℤ) (x z : G) :
    (∑ y : G, f (x-y) * f (z-y)) = corr f (z-x) := by
  have h := Equiv.sum_comp (Equiv.subLeft x) (fun i : G => f i * f (i + (z-x)))
  change (∑ y, f (x-y) * f ((x-y) + (z-x))) = _ at h
  have cancel (y : G) : (x-y) + (z-x) = z-y := by abel
  simpa only [cancel, corr] using h

private theorem mixed (a b : G → ℤ) (x z : G) :
    (∑ y : G, a (y-x) * b (z-y)) = ∑ y : G, b (y-x) * a (z-y) := by
  have h := Equiv.sum_comp (Equiv.subLeft (x+z)) (fun y : G => b (y-x) * a (z-y))
  change (∑ y, b ((x+z-y)-x) * a (z-(x+z-y))) = _ at h
  have h₁ (y : G) : (x+z-y)-x = z-y := by abel
  have h₂ (y : G) : z-(x+z-y) = y-x := by abel
  simpa only [h₁, h₂, mul_comm] using h

private def normalized (f : G → ℤ) (x : G) := total f * f x

private theorem normalize_total (f : G → ℤ) (h : Sign (total f)) : total (normalized f) = 1 := by
  simpa only [total, normalized, ← Finset.mul_sum] using sq_sign h

private theorem normalize_corr (f : G → ℤ) (h : Sign (total f)) (s : G) :
    corr (normalized f) s = corr f s := by
  apply Finset.sum_congr rfl
  intro i _
  change (total f * f i) * (total f * f (i+s)) = _
  rw [show (total f * f i) * (total f * f (i+s)) =
    (total f * total f) * (f i * f (i+s)) by ring, sq_sign h, one_mul]

private theorem normalize_sign (f : G → ℤ) (h : Sign (total f)) (hf : ∀ i, Sign (f i)) (x : G) :
    Sign (normalized f x) := by
  rcases h with h | h <;> rcases hf x with hx | hx <;> simp [normalized, Sign, h, hx]

private structure Row where
  left : ℤ
  right : ℤ
  first : G → ℤ
  second : G → ℤ

private def Row.entry (r : Row) : Ix → ℤ
  | .inl (.inl _) => r.left
  | .inl (.inr _) => r.right
  | .inr (.inl y) => r.first y
  | .inr (.inr y) => r.second y

private def row (a b : G → ℤ) : Ix → Row
  | .inl (.inl _) => ⟨-1, -1, fun _ => 1, fun _ => 1⟩
  | .inl (.inr _) => ⟨-1, 1, fun _ => 1, fun _ => -1⟩
  | .inr (.inl x) => ⟨1, 1, fun y => a (y-x), fun y => b (y-x)⟩
  | .inr (.inr x) => ⟨1, -1, fun y => b (x-y), fun y => -a (x-y)⟩

private theorem entry_signs (a b : G → ℤ) (ha : ∀ i, Sign (a i)) (hb : ∀ i, Sign (b i))
    (i j : Ix) : Sign ((row a b i).entry j) := by
  have negSign (x : G) : Sign (-a x) := by rcases ha x with h | h <;> simp [h, Sign]
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp only [row, Row.entry] <;> first | exact ha _ | exact hb _ | exact negSign _ | decide

private theorem dot_parts (r s : Row) :
    (∑ j : Ix, r.entry j * s.entry j) =
    r.left*s.left + r.right*s.right + ((∑ y, r.first y * s.first y) + ∑ y, r.second y * s.second y) := by
  simp [Ix, Fintype.sum_sum_type, Row.entry]

private theorem gram (a b : G → ℤ) (ha : total a = 1) (hb : total b = 1)
    (hc : ∀ s, corr a s + corr b s = (if s = 0 then 2396 else 0) - 2) (i j : Ix) :
    (∑ k, (row a b i).entry k * (row a b j).entry k) = if i = j then 2396 else 0 := by
  have forward (f : G → ℤ) (s : G) : (∑ y, f (y-s)) = total f := by
    simpa only [sub_eq_add_neg] using shift_sum f (-s)
  have revMixed (x z : G) :
      (∑ y : G, b (x-y) * a (y-z)) = ∑ y : G, a (x-y) * b (y-z) := by
    simpa only [mul_comm] using mixed a b z x
  have diagF (x z : G) : 2 + (corr a (x-z) + corr b (x-z)) =
      (if x = z then 2396 else 0) := by
    rw [hc]
    by_cases h : x = z
    · subst z; simp
    · simp [h, sub_ne_zero.mpr h]
  have diagB (x z : G) : 2 + (corr b (z-x) + corr a (z-x)) =
      (if x = z then 2396 else 0) := by
    rw [add_comm (corr b _) (corr a _), diagF z x]
    by_cases h : x = z
    · subst z; rfl
    · simp only [if_neg h, if_neg (Ne.symm h)]
  rw [dot_parts]
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [row, forward, reflect_sum, ha, hb, same_forward, same_backward,
      Finset.sum_neg_distrib, G, mixed a b, revMixed] <;> try (solve | ring)
  case inr.inl.inr.inl => exact diagF _ _
  case inr.inr.inr.inr => exact diagB _ _

end CyclicPair2396

open CyclicPair2396 in
theorem solution (a b : Fin 1197 → ℤ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ s : Fin 1197, s ≠ 0 → (∑ i, (a i * a (i+s) + b i * b (i+s))) = -2) :
    ∃ H : Matrix (Fin 2396) (Fin 2396) ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = (2396 : ℤ) • (1 : Matrix (Fin 2396) (Fin 2396) ℤ) := by
  classical
  have hc' := combined a b ha hb hc
  obtain ⟨sa,sb⟩ := total_signs a b hc'
  let A := normalized a
  let B := normalized b
  let e : Ix ≃ Fin 2396 := Fintype.equivFinOfCardEq (by simp [Ix, G])
  let H : Matrix (Fin 2396) (Fin 2396) ℤ := Matrix.of fun i j => (row A B (e.symm i)).entry (e.symm j)
  refine ⟨H, fun i j => entry_signs A B (normalize_sign a sa ha) (normalize_sign b sb hb) _ _, ?_⟩
  have hn (s : G) : corr A s + corr B s = (if s = 0 then 2396 else 0) - 2 := by
    simpa [A, B, normalize_corr a sa, normalize_corr b sb] using hc' s
  ext i j
  change (∑ k, (row A B (e.symm i)).entry (e.symm k) * (row A B (e.symm j)).entry (e.symm k)) = _
  rw [e.symm.sum_comp (fun k => (row A B (e.symm i)).entry k * (row A B (e.symm j)).entry k)]
  rw [gram A B (normalize_total a sa) (normalize_total b sb) hn]
  by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.smul_apply, h]
