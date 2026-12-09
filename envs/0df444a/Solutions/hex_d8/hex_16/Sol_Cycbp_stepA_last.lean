-- Prove2me | solution 1 for Cycbp.stepA_last
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T08:00:14.60202+00:00
-- url     : https://prove2.me/submissions/6cbeadae-54a6-4eb2-b107-7ae6414568d0

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_94.hex_19.Thm_Cycbp_Jg_sig_adj
import Theorems.hex_11.hex_c0.Thm_Cycbp_JJ_blocks
import Theorems.hex_7a.hex_2a.Thm_Cycbp_A_inner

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

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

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

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

/-- Two representatives `x = y + k` name the same vertex. -/
theorem cv_congr (hk : 0 < k) {x y : ℤ} (h : x = y + k) : cv hk x = cv hk y := by
  rw [h, cv_add_k]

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

theorem Jg_chord (hk2 : 2 ≤ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    (Jg k j).Adj (cv (by omega) 0) (cv (by omega) j) := by
  have hk : 0 < k := by omega
  have e0 : (cv hk 0).val = 0 := by have := cv_of_lt hk (x := 0) le_rfl (by omega); omega
  have ej : (cv hk j).val = j := by have := cv_of_lt hk (x := j) (by omega) (by omega); omega
  refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl ⟨e0, ej⟩))⟩
  rw [h] at e0
  omega

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

theorem JJ_chord (hk2 : 2 ≤ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) (i : ℕ) :
    (JJ k j i).Adj (cv (by omega) 0) (cv (by omega) j) :=
  le_proc k _ i (Jg_chord hk2 hj0 hjk)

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

theorem sigF_cv (hk : 0 < k) (j : ℕ) (x : ℤ) : sigF hk j (cv hk x) = cv hk ((j : ℤ) - x) := by
  unfold sigF
  rw [cv_eq_iff, Int.sub_emod, cv_val, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]

theorem Jg_map_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) :
    (Jg k j).map (sig (by omega) j) = Jg k j := by
  have hk : 0 < k := by omega
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact (Jg_sig_adj hk2 hjk a b).mpr h
  · intro h
    refine ⟨sigF hk j u, sigF hk j v, ?_, sigF_sigF hk j u, sigF_sigF hk j v⟩
    rw [← Jg_sig_adj hk2 hjk, sigF_sigF, sigF_sigF]
    exact h

/-- **By σ.** The image under `σ : c_x ↦ c_{j-x}` of an edge of `J_i` is an edge of `J_i`. -/
theorem JJ_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) :
    (JJ k j i).Adj (cv (by omega) ((j : ℤ) - x)) (cv (by omega) ((j : ℤ) - y)) := by
  have hk : 0 < k := by omega
  have e := proc_map (sig hk j) (Jg k j) k i
  rw [Jg_map_sig hk2 hjk] at e
  rw [← sigF_cv hk j x, ← sigF_cv hk j y]
  change (proc k (Jg k j) i).Adj _ _
  rw [e, SimpleGraph.map_adj]
  exact ⟨_, _, h, rfl, rfl⟩

end J

section Use

variable {k : ℕ}

/-- `JJ_sig` with the images named. -/
theorem JJ_sig' (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y x' y' : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) (ex : x' = j - x) (ey : y' = j - y) :
    (JJ k j i).Adj (cv (by omega) x') (cv (by omega) y') := by
  rw [ex, ey]; exact JJ_sig hk2 hjk i h

end Use

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

theorem adjArc (hk2 : 2 ≤ k) {j i : ℕ} (hj : 0 < j) (hjk : j < k) (H : HoldsArc k j i (by omega))
    {x y : ℤ} (h : Arc j i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k ∨
      (x = 0 ∧ y = j) ∨ (x = j ∧ y = 0)) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H x y h
  · exact JJ_cyc' hk2 j i (Or.inl h)
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inr (Or.inr h)))
  · exact JJ_chord hk2 hj hjk i
  · exact (JJ_chord hk2 hj hjk i).symm

section StepA

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
  (hY : j + 2 * i + 2 ≤ k) (H : HoldsArc k j i (by omega))

include hk5 hj3 hjo hi hY H

/-- (A1), `L' y_q`, `q` even, `2 ≤ q ≤ 2N-4`: `Y⁻, ↓[2N-1, q+1], ↑[0, q]`. -/
theorem A1_mid {q : ℕ} (hq2 : 2 ≤ q) (hqe : q % 2 = 0) (hqN : q + 4 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, j + 2 * i - q⟩, ⟨-(i : ℤ), true, q + 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((q : ℤ) - i) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- (A1), `L' y_{2N-2}`: `Y⁻, 2N-1, ↓[2N-4, 0], 2N-3, 2N-2`. -/
theorem A1_top :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, true, 1⟩, ⟨(j : ℤ) + i - 3, false, j + 2 * i - 2⟩, ⟨(j : ℤ) + i - 2, true, 2⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by ((simp only [List.mem_cons, List.not_mem_nil, or_false,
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
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _)) <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- **(A1)**: `L' y` for every `y ∈ I_i` with `y + i` even. -/
theorem A1 {y : ℤ} (h0 : -(i : ℤ) ≤ y) (h1 : y ≤ (j : ℤ) + i) (he : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  rcases (by omega : y = -(i : ℤ) ∨ y = (j : ℤ) + i - 1 ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i - 3)) with
    h | h | h
  · exact JJ_cyc' hk2 j (i + 1) (Or.inl (by omega))
  · rw [h]; exact A1_top hk5 hj3 hjo hi hY H
  · have := A1_mid hk5 hj3 hjo hi hY H (q := (y + i).toNat) (by omega) (by omega) (by omega)
    rwa [show ((y + i).toNat : ℤ) - i = y by omega] at this

/-- **(A1) by σ**: `R' y` for every `y ∈ I_i` with `y + i` odd. -/
theorem A1' {y : ℤ} (h0 : -(i : ℤ) ≤ y) (h1 : y ≤ (j : ℤ) + i) (ho : (y + i) % 2 = 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) + i + 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1)
    (A1 hk5 hj3 hjo hi hY H (y := (j : ℤ) - y) (by omega) (by omega) (by omega)) (by ring) (by ring)

end StepA

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {k : ℕ}

/-- **Step A, `|Y_i| = 1`:** `Last` after round `i + 1`. -/
theorem solution (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
    (hY : j + 2 * i + 2 = k) (H : HoldsArc k j i (by omega)) : HoldsLast k j i (i + 1) (by omega) := by
  have hk : 0 < k := by omega
  have hu : cv hk (-(i : ℤ) - 1) = cv hk ((j : ℤ) + i + 1) := (cv_congr hk (by omega)).symm
  intro x y hC
  unfold LastP at hC
  rcases hC with hC | ⟨hx, hy0, hy1⟩ | ⟨hy, hx0, hx1⟩
  · exact A_inner hk5 hj3 hjo hi hY.le H hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1
      hC.2.2.2.2.2.1 hC.2.2.2.2.2.2
  · rw [hx]
    rcases Int.emod_two_eq_zero_or_one (y + i) with h | h
    · have := A1 hk5 hj3 hjo hi hY.le H hy0 hy1 h
      rwa [hu] at this
    · exact A1' hk5 hj3 hjo hi hY.le H hy0 hy1 h
  · rw [hy]
    rcases Int.emod_two_eq_zero_or_one (x + i) with h | h
    · have := (A1 hk5 hj3 hjo hi hY.le H hx0 hx1 h).symm
      rwa [hu] at this
    · exact (A1' hk5 hj3 hjo hi hY.le H hx0 hx1 h).symm
