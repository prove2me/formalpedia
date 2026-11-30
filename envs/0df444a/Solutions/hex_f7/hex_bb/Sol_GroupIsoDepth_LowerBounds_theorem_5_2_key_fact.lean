-- Prove2me | solution 1 for GroupIsoDepth.LowerBounds.theorem_5_2_key_fact
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T15:10:53.572789+00:00
-- url     : https://prove2.me/submissions/a3e910f2-cbfc-4ebd-b0ca-f7772e92d64a

import Mathlib
import Definitions.hex_5b.hex_b3.Def_GroupIsoDepth_LowerBounds_CayleyTables

/-!
Informal proof.
(1) Row `i` of a Latin square `T` is a bijection `f : Fin n → Fin n`. The value `T' i j` lies in
`[n]`, so `f b = T' i j` for some `b`. If `b ≠ j`, then `T' i b = T i b = T' i j`, and injectivity of
row `i` of `T'` gives `b = j`, a contradiction. So `b = j` and `T i j = T' i j`.
(2) Let `v = (i, j, b)`. Every entry other than `(i, j)` is a sum of bits that all agree, so the
entries agree off `(i, j)`, and by (1) `entry x i j = entry x' i j`. In that sum all terms except
the one for bit `b` agree, so the terms `[x v]·2^b` and `[x' v]·2^b` are equal, and `2^b ≠ 0`.
-/

open GroupIsoDepth.LowerBounds

theorem key_part1 (n : ℕ) (T T' : Fin n → Fin n → ℕ) (hT : IsLatinSquare T)
    (hT' : IsLatinSquare T') (i j : Fin n)
    (hoff : ∀ a b : Fin n, (a, b) ≠ (i, j) → T a b = T' a b) : T i j = T' i j := by
  obtain ⟨h, hrow, -⟩ := hT
  obtain ⟨h', hrow', -⟩ := hT'
  obtain ⟨b, hb⟩ := (hrow i).2 ⟨T' i j, h' i j⟩
  have hb' : T i b = T' i j := congrArg Fin.val hb
  by_cases hbj : b = j
  · subst hbj; exact hb'
  · exfalso
    have hne : (i, b) ≠ (i, j) := fun e => hbj (Prod.ext_iff.1 e).2
    have := hoff i b hne
    have heq : (fun c => (⟨T' i c, h' i c⟩ : Fin n)) b = (fun c => (⟨T' i c, h' i c⟩ : Fin n)) j :=
      Fin.ext (by simp only; omega)
    exact hbj ((hrow' i).1 heq)

theorem solution (n : ℕ) :
    (∀ T T' : Fin n → Fin n → ℕ, IsLatinSquare T → IsLatinSquare T' →
      ∀ i j : Fin n, (∀ a b : Fin n, (a, b) ≠ (i, j) → T a b = T' a b) → T i j = T' i j) ∧
    (∀ x x' : TableVar n → Bool, LatinSq n x → LatinSq n x' →
      ∀ v : TableVar n, (∀ w : TableVar n, w ≠ v → x w = x' w) → x v = x' v) := by
  refine ⟨key_part1 n, ?_⟩
  intro x x' hx hx' v hv
  obtain ⟨i, j, b⟩ := v
  have hoff : ∀ a c : Fin n, (a, c) ≠ (i, j) → entry x a c = entry x' a c := by
    intro a c hac
    unfold entry
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv (a, c, k) (fun e => hac (by simp_all))]
  have hij := key_part1 n _ _ hx hx' i j hoff
  unfold entry at hij
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hij
  have hrest : ∑ k ∈ Finset.univ.erase b, (if x (i, j, k) then 2 ^ (k : ℕ) else 0) =
      ∑ k ∈ Finset.univ.erase b, (if x' (i, j, k) then 2 ^ (k : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hv (i, j, k) (fun e => (Finset.ne_of_mem_erase hk) (by simp_all))]
  rw [hrest, Nat.add_right_cancel_iff] at hij
  have hp : (2 : ℕ) ^ (b : ℕ) ≠ 0 := by positivity
  cases h1 : x (i, j, b) <;> cases h2 : x' (i, j, b) <;> simp_all
