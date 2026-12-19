-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.sec_B_10_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T01:36:43.555773+00:00
-- url     : https://prove2.me/submissions/f4df7ad7-e45c-4fb7-9f7f-5afe40439eba

import Mathlib
import Definitions.hex_ba.hex_98.Def_RandOrderKnapGAP_Integral_DummyInsertion

open scoped BigOperators
open RandOrderKnapGAP.Integral Finset
noncomputable section
namespace Insertion81
variable {n d m : ℕ}
def count (f : Fin n → Fin m) (t : Fin m) : ℕ :=
  (univ.filter fun j => f j < t).card

lemma leN (f : Fin n → Fin m) (t : Fin m) : count f t ≤ n := by
  simpa [count] using card_filter_le (s := univ) (fun j => f j < t)

lemma ltN (f : Fin n → Fin m) (j : Fin n) : count f (f j) < n := by
  unfold count
  simpa using card_lt_univ_of_notMem (s := univ.filter (fun i => f i < f j)) (x := j) (by simp)

lemma strict (f : Fin n → Fin m) {i j : Fin n} (h : f i < f j) :
    count f (f i) < count f (f j) := by
  apply card_lt_card
  constructor
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 h⟩
  · intro hs
    have hi := hs (show i ∈ univ.filter (fun k => f k < f j) by simp [h])
    simp at hi

def order (f : Fin n → Fin m) (hf : Function.Injective f) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (⟨count f (f i), ltN f i⟩ : Fin n))
    (Finite.injective_iff_bijective.mp (by
      intro i j e
      have eq : count f (f i) = count f (f j) := congrArg Fin.val e
      rcases lt_trichotomy (f i) (f j) with h|h|h
      · exact False.elim ((strict f h).ne eq)
      · exact hf h
      · exact False.elim ((strict f h).ne eq.symm)))

variable (τ : Fin (n+d) ≃ Fin n ⊕ Fin d)
abbrev L (i : Fin n) := τ.symm (.inl i)
abbrev R (i : Fin d) := τ.symm (.inr i)
lemma li : Function.Injective (L τ) :=
  fun _ _ h => Sum.inl.inj (τ.symm.injective h)

lemma left (t : Fin (n+d)) : realsBefore τ t = count (L τ) t := by
  classical
  unfold realsBefore count
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp τ.symm, Fintype.sum_sum_type]
  simp [L]

lemma right (t : Fin (n+d)) : dummiesBefore τ t = count (R τ) t := by
  classical
  unfold dummiesBefore count
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp τ.symm, Fintype.sum_sum_type]
  simp [R]

lemma total (t : Fin (n+d)) : count (L τ) t + count (R τ) t = t.val := by
  have e : univ.filter (fun i => i < t) = Iio t := by ext; simp
  have v := congrArg Finset.card e
  rw [Fin.card_Iio] at v
  unfold count
  rw [← v]
  simp only [Finset.card_filter]
  conv_rhs => rw [← Equiv.sum_comp τ.symm, Fintype.sum_sum_type]

lemma fact (k : ℕ) : (∏ t : Fin k, ((k - t.val : ℕ) : ℝ)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ,Nat.factorial_succ]
    simpa using congrArg (fun x : ℝ => ((k:ℝ)+1)*x) ih

def winner : Equiv.Perm (Fin n) := (order (L τ) (li τ)).symm

lemma rank (σ : Equiv.Perm (Fin n)) (h : insertionProb σ τ ≠ 0) (i : Fin n) :
    (σ.symm i).val = count (L τ) (L τ i) := by
  by_contra hne
  apply h
  unfold insertionProb
  apply Finset.prod_eq_zero (mem_univ (L τ i))
  have e : τ (L τ i) = .inl i := τ.apply_symm_apply _
  simp [insertionStep,e,left,hne]

def weight (x : Fin n ⊕ Fin d) : ℝ :=
  Sum.elim (fun i => ((n - count (L τ) (L τ i) : ℕ) : ℝ)) (fun _ => 1) x

lemma step (t : Fin (n+d)) :
    insertionStep (winner τ) τ t = weight τ (τ t) / ((n+d-t.val : ℕ) : ℝ) := by
  have eq : ((n - count (L τ) t : ℕ) : ℝ) + ((d - count (R τ) t : ℕ) : ℝ) =
      ((n+d-t.val : ℕ) : ℝ) := by
    rw [← Nat.cast_add]
    have := total τ t
    have := leN (L τ) t
    have := leN (R τ) t
    congr 1
    omega
  unfold insertionStep
  rw [left,right]
  dsimp only
  rw [eq]
  cases e : τ t with
  | inl i =>
    have ti : L τ i = t := τ.symm_apply_eq.mpr e.symm
    have u : ((winner τ).symm i).val = count (L τ) t := by
      change count (L τ) (L τ i) = _
      rw [ti]
    simp [weight,u,ti]
  | inr i =>
    have ti : R τ i = t := τ.symm_apply_eq.mpr e.symm
    have lt := ltN (R τ) i
    rw [ti] at lt
    have nz : ((d - count (R τ) t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt lt).ne'
    simp only [weight,Sum.elim_inr]
    rw [div_mul_div_comm,mul_comm _ ((d - count (R τ) t : ℕ) : ℝ),mul_div_mul_left _ _ nz]

lemma chance : insertionProb (winner τ) τ = (n.factorial : ℝ) / (n+d).factorial := by
  unfold insertionProb
  simp_rw [step]
  rw [prod_div_distrib, fact, Equiv.prod_comp τ (weight τ), Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,prod_const_one,mul_one]
  let f := fun i : Fin n => ((n - i.val : ℕ) : ℝ)
  exact congrArg (fun x : ℝ => x / (n+d).factorial)
    ((Equiv.prod_comp (order (L τ) (li τ)) f).trans (fact n))

end Insertion81
open Insertion81

theorem solution (n d : ℕ) :
    (∀ τ : Fin (n + d) ≃ Fin n ⊕ Fin d,
      (∑ σ : Equiv.Perm (Fin n), insertionProb σ τ) / (Nat.factorial n : ℝ)
        = 1 / (Nat.factorial (n + d) : ℝ)) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (τ : Fin (n + d) ≃ Fin n ⊕ Fin d), insertionProb σ τ ≠ 0 →
      ∀ j j' : Fin n, (σ.symm j < σ.symm j' ↔ τ.symm (Sum.inl j) < τ.symm (Sum.inl j'))) := by
  classical
  constructor
  · intro τ
    rw [sum_eq_single (winner τ)]
    · rw [chance,div_right_comm,div_self]
      exact_mod_cast (Nat.factorial_pos n).ne'
    · intro σ _ h
      by_contra hn
      apply h
      have he : σ.symm = order (L τ) (li τ) := by
        apply Equiv.ext
        intro i
        apply Fin.ext
        exact rank τ σ hn i
      exact congrArg Equiv.symm he
    · simp
  · intro σ τ hn i j
    rw [Fin.lt_def,rank τ σ hn i,rank τ σ hn j]
    refine ⟨fun h => ?_,fun h => strict (L τ) h⟩
    change L τ i < L τ j
    rcases lt_trichotomy (L τ i) (L τ j) with q|q|q
    · exact q
    · rw [q] at h
      exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (strict (L τ) q))

end
