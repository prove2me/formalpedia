-- Prove2me | solution 1 for IntegerBoxSieve.sum_inv_sq_le_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:58:16.850837+00:00
-- url     : https://prove2.me/submissions/38d25d6f-6438-4017-b2df-36112372be13

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false


section



namespace IntegerBoxSieve

/-- The tail of a finite sum of reciprocal squares is bounded by the
telescoping majorant `1 / ((n-1) * n)`. -/
theorem _root_.solution (B : ℕ) (hB : 0 < B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, B < p) :
    ∑ p ∈ S, (1 : ℚ)/(p : ℚ)^2 ≤ 1/(B : ℚ) := by
  let F (i : ℕ) : ℚ := 1/((B+i : ℕ) : ℚ) - 1/((B+i+1 : ℕ) : ℚ)
  let ix (p : ℕ) := p-(B+1)
  have hF (i : ℕ) : 0 ≤ F i := by
    apply sub_nonneg.mpr
    push_cast
    apply one_div_le_one_div_of_le
    · have : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
      positivity
    · linarith
  have hterm (p : ℕ) (hp : p ∈ S) : (1 : ℚ)/(p : ℚ)^2 ≤ F (ix p) := by
    have hBp := hS p hp
    have h₁ : B+ix p = p-1 := by dsimp [ix]; omega
    have h₂ : B+ix p+1 = p := by dsimp [ix]; omega
    have hp' : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
    unfold F
    rw [h₂,h₁,Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one]
    have hp0 : 0 < (p : ℚ) := by linarith
    have hm0 : 0 < (p : ℚ)-1 := by linarith
    have he : 1/((p : ℚ)-1) - 1/(p : ℚ) = 1/((p : ℚ)*((p : ℚ)-1)) := by
      field_simp [hp0.ne',hm0.ne']
      ring
    rw [he,pow_two]
    exact one_div_le_one_div_of_le (mul_pos hp0 hm0)
      (mul_le_mul_of_nonneg_left (by linarith) hp0.le)
  have hinj : Set.InjOn ix (↑S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hS a ha
    have hb' := hS b hb
    dsimp [ix] at hab
    omega
  let n := S.sup id + 1
  have hsub : S.image ix ⊆ Finset.range n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_range.mpr
    exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp))
  have htele (k : ℕ) : ∑ i ∈ Finset.range k, F i =
      (1 : ℚ)/(B : ℚ) - 1/((B+k : ℕ) : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ,ih]
        unfold F
        rw [← Nat.add_assoc]
        ring
  calc
    _ ≤ ∑ p ∈ S, F (ix p) := Finset.sum_le_sum hterm
    _ = ∑ i ∈ S.image ix, F i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range n, F i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hF i)
    _ ≤ _ := by rw [htele]; exact sub_le_self _ (by positivity)





end IntegerBoxSieve

end
