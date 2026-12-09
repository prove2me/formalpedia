-- Prove2me | solution 1 for Cycbp.K_arc
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:23:34.49075+00:00
-- url     : https://prove2.me/submissions/bdb57b0c-f3ef-4f83-85c8-d0f091e908eb

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks
import Theorems.hex_76.hex_c3.Thm_Cycbp_K1lt

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

section Coord

variable {k : ℕ}

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

end Coord

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

/-- Cycle edges in any orientation and through the wrap, by representatives. -/
theorem JJ_cyc' (hk2 : 2 ≤ k) (j i : ℕ) {x y : ℤ}
    (h : y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact JJ_cyc hk2 j i x
  · exact (JJ_cyc hk2 j i y).symm
  · rw [← cv_add_k hk (x + 1 - k), show x + 1 - k + k = x + 1 by ring]
    exact JJ_cyc hk2 j i x
  · rw [← cv_add_k hk (y + 1 - k), show y + 1 - k + k = y + 1 by ring]
    exact (JJ_cyc hk2 j i y).symm

theorem JJ_mono {j i : ℕ} {a b : Fin k} (h : (JJ k j i).Adj a b) : (JJ k j (i + 1)).Adj a b :=
  proc_mono k _ (Nat.le_succ i) h

end J

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

theorem adjHub (hk2 : 2 ≤ k) {j g : ℕ} (H : HoldsHub k j g (by omega))
    {x y : ℤ} (h : HubP j g x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j g).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j g (Or.inl h)
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inr h)))

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

/-- (K2), `z_{N-1} z_N`: `↓[N-1, -1], L⁻, ↓[2N, N+1], x₀, N`. -/
theorem K2a :
    (JJ k j (g + 1)).Adj (cv (by omega) ((g : ℤ) - 1)) (cv (by omega) ((g : ℤ) + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(g : ℤ) - 1, false, 2 * g⟩
    [⟨(k : ℤ) - g - 1, false, k - 2 * g - 2⟩, ⟨(g : ℤ), true, 2⟩]
    (-(g : ℤ)) ((g : ℤ) - 1) ((g : ℤ) + 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_
    (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K2), `z_0 z_{2N-1}`: `↑[0, N-1], x₀, -1, L⁻, 2N, ↑[N, 2N-1]`. -/
theorem K2b :
    (JJ k j (g + 1)).Adj (cv (by omega) (1 - (g : ℤ))) (cv (by omega) ((j : ℤ) + g - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨1 - (g : ℤ), true, 2 * g⟩
    [⟨-(g : ℤ), true, 1⟩, ⟨(k : ℤ) - g - 1, false, k - 4 * g⟩, ⟨(g : ℤ) + 1, true, j - 1⟩]
    (-(g : ℤ)) (1 - (g : ℤ)) ((j : ℤ) + g - 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) ?_
    (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega)))
  ((simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- **(K1)**: every pair of equal colour in `I_g \ {x₀}`. -/
theorem K1 {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + g) (hy0 : -(g : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + g) (hxg : x ≠ g) (hyg : y ≠ g) (hxy : x ≠ y) (hb : ¬ BicP j x y) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases (by omega : x < y ∨ y < x) with hlt | hlt
  · exact K1lt hk5 hg2 hj hjh H hx0 hy1 hxg hyg hlt hb
  · refine (K1lt hk5 hg2 hj hjh H hy0 hx1 hyg hxg hlt ?_).symm
    intro hb'; apply hb; unfold BicP at hb' ⊢; omega

end StepK

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
variable {k : ℕ}
variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))
include hk5 hg2 hj hjh H

/-- Every pair of `I_g = [-g, j+g]` other than `c_{-g} c_{j+g}` is an edge of `J_{g+1}`. -/
theorem solution {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + g) (hy0 : -(g : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + g) (hxy : x ≠ y) (n1 : ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g))
    (n2 : ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g)) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  by_cases hxg : x = g
  · exact JJ_mono (H x y (Or.inl ⟨hxg, by omega, hy0, hy1⟩))
  by_cases hyg : y = g
  · exact JJ_mono (H x y (Or.inr (Or.inl ⟨hyg, by omega, hx0, hx1⟩)))
  by_cases hb : BicP j x y
  · by_cases e : (x = (g : ℤ) - 1 ∧ y = (g : ℤ) + 1) ∨ (y = (g : ℤ) - 1 ∧ x = (g : ℤ) + 1) ∨
        (x = 1 - (g : ℤ) ∧ y = (j : ℤ) + g - 1) ∨ (y = 1 - (g : ℤ) ∧ x = (j : ℤ) + g - 1)
    swap
    · exact JJ_mono (H x y (Or.inr (Or.inr ⟨hx0, hx1, hy0, hy1, hb, by omega, by omega, by omega,
        by omega, by omega, by omega⟩)))
    rcases e with h | h | h | h
    · rw [h.1, h.2]; exact K2a hk5 hg2 hj hjh H
    · rw [h.1, h.2]; exact (K2a hk5 hg2 hj hjh H).symm
    · rw [h.1, h.2]; exact K2b hk5 hg2 hj hjh H
    · rw [h.1, h.2]; exact (K2b hk5 hg2 hj hjh H).symm
  · exact K1 hk5 hg2 hj hjh H hx0 hx1 hy0 hy1 hxg hyg hxy hb
