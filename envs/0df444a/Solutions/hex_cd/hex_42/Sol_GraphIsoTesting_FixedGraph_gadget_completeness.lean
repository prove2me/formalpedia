-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.gadget_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:33.957611+00:00
-- url     : https://prove2.me/submissions/7abbbabc-2c64-4250-829a-97e268a0f5e8

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget

namespace GraphIsoTesting.FixedGraph

def GAD_idx (v : Fin 3 → Bit) : Fin 4 :=
  if v 0 = 0 then (if v 1 = 0 then 0 else 1) else (if v 1 = 0 then 2 else 3)

theorem GAD_alpha_idx : ∀ (v : Fin 3 → Bit), v 0 + v 1 + v 2 = 0 →
    ∀ l, alphaBit (GAD_idx v) l = v l := by decide

theorem GAD_idx_alpha : ∀ a : Fin 4, GAD_idx (alphaBit a) = a := by decide

theorem GAD_alpha_sum : ∀ a : Fin 4, alphaBit a 0 + alphaBit a 1 + alphaBit a 2 = 0 := by decide

theorem GAD_two (z : Bit) : z + z = 0 := by
  rw [← two_mul]; simp [show (2 : Bit) = 0 from rfl]

theorem GAD_ne_zero (z : Bit) (hz : z ≠ 0) : z = 1 := by
  revert z; decide

variable {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)

theorem GAD_c_mem (j : Fin m) (l : Fin 3) : A j (rowColumn A h j l) ≠ 0 := by
  classical
  unfold rowColumn
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (h.1 j) l)).2

theorem GAD_c_inj (j : Fin m) : Function.Injective (rowColumn A h j) := by
  classical
  unfold rowColumn
  exact (Finset.orderEmbOfFin _ _).injective

theorem GAD_row_sum (x : Fin k → Bit) (j : Fin m) :
    A.mulVec x j = ∑ l : Fin 3, x (rowColumn A h j l) := by
  classical
  have hsupp : (Finset.univ.filter fun i => A j i ≠ 0) =
      Finset.univ.map ((Finset.univ.filter fun i => A j i ≠ 0).orderEmbOfFin (h.1 j)).toEmbedding := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hi
      have h2 : i ∈ Set.range ((Finset.univ.filter fun i => A j i ≠ 0).orderEmbOfFin (h.1 j)) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      exact h2
    · rintro ⟨l, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ l
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_ne_zero]
  have : (Finset.univ.filter fun i => A j i * x i ≠ 0) ⊆ (Finset.univ.filter fun i => A j i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro h0; apply hi; rw [h0, zero_mul]
  rw [Finset.sum_subset this (by
    intro i hi hni
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hni
    exact hni)]
  rw [hsupp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro l _
  have h1 := GAD_c_mem A h j l
  unfold rowColumn at h1
  simp only [RelEmbedding.coe_toEmbedding]
  rw [GAD_ne_zero _ h1, one_mul]
  rfl

variable (b : Fin m → Bit) (x : Fin k → Bit)

noncomputable def GAD_w (j : Fin m) (a : Fin 4) : Fin 3 → Bit :=
  fun l => alphaBit a l + b j + x (rowColumn A h j l)

noncomputable def GAD_phi : GadgetVertex m k → GadgetVertex m k
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr (i, s)) => .inl (.inr (i, s + x i))
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr (j, a)) => .inr (.inr (j, GAD_idx (GAD_w A h b x j a)))

theorem GAD_w_sum (hb : b = A.mulVec x) (j : Fin m) (a : Fin 4) :
    GAD_w A h b x j a 0 + GAD_w A h b x j a 1 + GAD_w A h b x j a 2 = 0 := by
  have hs := GAD_row_sum A h x j
  rw [← hb, Fin.sum_univ_three] at hs
  have ha := GAD_alpha_sum a
  simp only [GAD_w]
  have : alphaBit a 0 + b j + x (rowColumn A h j 0) + (alphaBit a 1 + b j + x (rowColumn A h j 1)) +
      (alphaBit a 2 + b j + x (rowColumn A h j 2)) =
      (alphaBit a 0 + alphaBit a 1 + alphaBit a 2) + (b j + b j) +
      (b j + (x (rowColumn A h j 0) + x (rowColumn A h j 1) + x (rowColumn A h j 2))) := by ring
  rw [this, ha, ← hs, GAD_two, GAD_two]; simp

theorem GAD_alpha_phi (hb : b = A.mulVec x) (j : Fin m) (a : Fin 4) (l : Fin 3) :
    alphaBit (GAD_idx (GAD_w A h b x j a)) l = alphaBit a l + b j + x (rowColumn A h j l) :=
  GAD_alpha_idx _ (GAD_w_sum A h b x hb j a) l

theorem GAD_phi_phi (hb : b = A.mulVec x) (v : GadgetVertex m k) :
    GAD_phi A h b x (GAD_phi A h b x v) = v := by
  rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩))
  · rfl
  · simp [GAD_phi, add_assoc, GAD_two]
  · rfl
  · simp only [GAD_phi]
    congr
    have : GAD_w A h b x j (GAD_idx (GAD_w A h b x j a)) = alphaBit a := by
      funext l
      simp only [GAD_w]
      rw [GAD_alpha_phi A h b x hb]
      have : alphaBit a l + b j + x (rowColumn A h j l) + b j + x (rowColumn A h j l) =
        alphaBit a l + (b j + b j) + (x (rowColumn A h j l) + x (rowColumn A h j l)) := by ring
      rw [this, GAD_two, GAD_two]; simp
    rw [this, GAD_idx_alpha]

theorem GAD_adj_iff (hb : b = A.mulVec x) (u v : GadgetVertex m k) :
    (gadgetGraph A h b).Adj u v ↔ (gadgetGraph A h 0).Adj (GAD_phi A h b x u) (GAD_phi A h b x v) := by
  have key : ∀ (j : Fin m) (a : Fin 4) (i : Fin k) (s : Bit),
      (∃ l, rowColumn A h j l = i ∧ alphaBit a l + b j = s) ↔
      (∃ l, rowColumn A h j l = i ∧ alphaBit (GAD_idx (GAD_w A h b x j a)) l + (0 : Fin m → Bit) j = s + x i) := by
    intro j a i s
    simp only [GAD_alpha_phi A h b x hb, Pi.zero_apply, add_zero]
    constructor
    · rintro ⟨l, hl, hs⟩; exact ⟨l, hl, by rw [hl, hs]⟩
    · rintro ⟨l, hl, hs⟩
      refine ⟨l, hl, ?_⟩
      rw [hl] at hs
      have := congrArg (· + x i) hs
      simpa [add_assoc, GAD_two] using this
  rcases u with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩)) <;> rcases v with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
    simp only [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, GAD_phi, ne_eq, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, not_false_eq_true, true_and, or_false, false_or,
      and_false, false_and, not_true_eq_false]
  all_goals first
    | rfl
    | exact key _ _ _ _
    | (constructor <;> intro hh <;> simp_all)
    | skip

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) (hb : b ∈ matrixImage A) :
    Nonempty (gadgetGraph A h b ≃g gadgetGraph A h 0) := by
  obtain ⟨x, hx⟩ := hb
  have hb' : b = A.mulVec x := hx.symm
  let e : GadgetVertex m k ≃ GadgetVertex m k :=
    ⟨GAD_phi A h b x, GAD_phi A h b x, GAD_phi_phi A h b x hb', GAD_phi_phi A h b x hb'⟩
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  exact (GAD_adj_iff A h b x hb' u v).symm
