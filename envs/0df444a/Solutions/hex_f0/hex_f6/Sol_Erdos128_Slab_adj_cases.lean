-- Prove2me | solution 1 for Erdos128.Slab.adj_cases
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:42.134903+00:00
-- url     : https://prove2.me/submissions/ced04202-65a0-4669-a935-67ef716fd31c

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

section
namespace Erdos128.Slab

open Finset

noncomputable section

instance (S : Finset (Fin 5)) : Decidable (Indep S) := by unfold Indep; infer_instance

theorem pos_mem : ∀ S : Finset (Fin 5), Indep S → ∀ i, pos S i ∈ cand S := by decide

theorem shadow_form : ∀ S : Finset (Fin 5), Indep S → 2 ≤ S.card → ∃ k, S = {k - 1, k + 1} := by
  decide

theorem pos_shadow : ∀ k i : Fin 5, pos {k - 1, k + 1} i = k := by decide

theorem shadow_adj : ∀ k k' : Fin 5, (k' = k + 1 ∨ k = k' + 1) ∨
    ∃ j : Fin 5, (j = k - 1 ∨ j = k + 1) ∧ (j = k' - 1 ∨ j = k' + 1) := by decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

omit [Fintype V] [DecidableRel G.Adj] in
theorem not_triangle (hG : G.CliqueFree 3) {a b d : V} (hab : G.Adj a b) (had : G.Adj a d)
    (hbd : G.Adj b d) : False :=
  hG {a, b, d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)

omit [Fintype V] in
theorem nbrs_indep (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) : Indep (nbrs G c v) := by
  rintro j ⟨h1, h2⟩
  simp only [nbrs, mem_filter, mem_univ, true_and] at h1 h2
  exact not_triangle hG h1 h2 ((hC.adj j (j + 1)).mpr (Or.inl rfl))

omit [Fintype V] in
theorem fold_cyc (hC : IsInducedC5 G c) (i k : Fin 5) : fold G c i (c k) = k := by
  simp [fold, cyc, Function.leftInverse_invFun hC.inj k]

omit [Fintype V] in
theorem fold_off {i : Fin 5} {v : V} (hv : v ∉ cyc c) : fold G c i v = pos (nbrs G c v) i := by
  simp [fold, hv]

omit [Fintype V] in
/-- An off-cycle vertex folds next to each of its cycle-neighbours. -/
theorem fold_next (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (i : Fin 5) {v : V}
    (hv : v ∉ cyc c) {a : Fin 5} (ha : G.Adj v (c a)) :
    fold G c i v = a + 1 ∨ a = fold G c i v + 1 := by
  rw [fold_off hv]
  have hm := pos_mem _ (nbrs_indep hG hC v) i
  simp only [cand, mem_filter, mem_univ, true_and] at hm
  rcases hm a (by simp [nbrs, ha]) with h | h
  · left; rw [h]; abel
  · right; exact h

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}
theorem solution (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (i : Fin 5) {u v : V}
    (huv : G.Adj u v) :
    (fold G c i v = fold G c i u + 1 ∨ fold G c i u = fold G c i v + 1) ∨
      (u ∈ U G c ∧ v ∉ cyc c) ∨ (v ∈ U G c ∧ u ∉ cyc c) := by
  by_cases hu : u ∈ cyc c <;> by_cases hv : v ∈ cyc c
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hu
    obtain ⟨b, -, rfl⟩ := mem_image.mp hv
    left; rw [fold_cyc hC, fold_cyc hC]; exact (hC.adj a b).mp huv
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hu
    left; rw [fold_cyc hC]
    exact fold_next hG hC i hv huv.symm
  · obtain ⟨b, -, rfl⟩ := mem_image.mp hv
    left; rw [fold_cyc hC]
    exact (fold_next hG hC i hu huv).symm
  · by_cases hcu : (nbrs G c u).card ≤ 1
    · exact Or.inr (Or.inl ⟨by simp [U, hu, hcu], hv⟩)
    by_cases hcv : (nbrs G c v).card ≤ 1
    · exact Or.inr (Or.inr ⟨by simp [U, hv, hcv], hu⟩)
    push Not at hcu hcv
    obtain ⟨k, hk⟩ := shadow_form _ (nbrs_indep hG hC u) hcu
    obtain ⟨k', hk'⟩ := shadow_form _ (nbrs_indep hG hC v) hcv
    rw [fold_off hu, fold_off hv, hk, hk', pos_shadow, pos_shadow]
    rcases shadow_adj k k' with h | ⟨j, hj, hj'⟩
    · exact Or.inl h
    · exfalso
      have h1 : j ∈ nbrs G c u := by rw [hk]; rcases hj with rfl | rfl <;> simp
      have h2 : j ∈ nbrs G c v := by rw [hk']; rcases hj' with rfl | rfl <;> simp
      simp only [nbrs, mem_filter, mem_univ, true_and] at h1 h2
      exact not_triangle hG huv h1 h2
