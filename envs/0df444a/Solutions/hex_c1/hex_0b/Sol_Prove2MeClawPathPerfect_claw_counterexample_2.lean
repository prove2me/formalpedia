-- Prove2me | solution 2 for Prove2MeClawPathPerfect.claw_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T17:33:28.420567+00:00
-- url     : https://prove2.me/submissions/c2f61f6e-1971-449c-8c94-a7c78e3a5ac3

import Mathlib
import Definitions.hex_54.hex_f7.Def_Prove2MeClawPathPerfect
set_option autoImplicit false
open Prove2MeClawPathPerfect

namespace ClawP

def eS : List ℕ := [0, 0, 0, 1, 1, 1, 2, 4, 4, 5, 5, 6, 6, 7, 7, 8, 10, 10, 10, 11, 11, 11, 12, 14, 14, 15, 15, 16, 16, 17, 17, 18, 20, 20, 20, 21, 21, 21, 22, 24, 24, 25, 25, 26, 26, 27, 27, 28, 30, 31, 31, 32]
def eT : List ℕ := [2, 3, 4, 2, 3, 5, 3, 7, 32, 6, 30, 8, 9, 8, 9, 9, 12, 13, 14, 12, 13, 15, 13, 17, 33, 16, 30, 18, 19, 18, 19, 19, 22, 23, 24, 22, 23, 25, 23, 27, 33, 26, 31, 28, 29, 28, 29, 29, 34, 32, 34, 33]
def sv (i : Fin 52) : ℕ := eS.getD i.val 0
def tv (i : Fin 52) : ℕ := eT.getD i.val 0

def G : SimpleGraph (Fin 52) where
  Adj i j := i ≠ j ∧ (sv i = sv j ∨ sv i = tv j ∨ tv i = sv j ∨ tv i = tv j)
  symm := ⟨fun i j ⟨h, hh⟩ => ⟨h.symm, by rcases hh with h|h|h|h <;> simp [h]⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem sv_lt : ∀ i : Fin 52, sv i < 35 := by decide +kernel
theorem tv_lt : ∀ i : Fin 52, tv i < 35 := by decide +kernel
theorem st_ne : ∀ i : Fin 52, sv i ≠ tv i := by decide +kernel


instance : DecidableRel G.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (sv i = sv j ∨ sv i = tv j ∨ tv i = sv j ∨ tv i = tv j)))

theorem adj_of_share (x y : Fin 52) (w : ℕ) (hx : sv x = w ∨ tv x = w) (hy : sv y = w ∨ tv y = w)
    (hxy : x ≠ y) : G.Adj x y :=
  ⟨hxy, by rcases hx with h|h <;> rcases hy with h'|h' <;> simp [h, h']⟩

theorem noclaw : ¬ Induces G claw := by
  rintro ⟨f, hf⟩
  have h01 : G.Adj (f 0) (f 1) := (hf 0 1).2 (by unfold claw; decide)
  have h02 : G.Adj (f 0) (f 2) := (hf 0 2).2 (by unfold claw; decide)
  have h03 : G.Adj (f 0) (f 3) := (hf 0 3).2 (by unfold claw; decide)
  have n12 : ¬ G.Adj (f 1) (f 2) := fun h => by have := (hf 1 2).1 h; revert this; unfold claw; decide
  have n13 : ¬ G.Adj (f 1) (f 3) := fun h => by have := (hf 1 3).1 h; revert this; unfold claw; decide
  have n23 : ¬ G.Adj (f 2) (f 3) := fun h => by have := (hf 2 3).1 h; revert this; unfold claw; decide
  have t : ∀ x, G.Adj (f 0) x → (sv x = sv (f 0) ∨ tv x = sv (f 0)) ∨ (sv x = tv (f 0) ∨ tv x = tv (f 0)) := by
    rintro x ⟨_, h⟩
    rcases h with h|h|h|h <;> simp [h]
  have d12 : f 1 ≠ f 2 := fun h => by have := f.injective h; revert this; decide
  have d13 : f 1 ≠ f 3 := fun h => by have := f.injective h; revert this; decide
  have d23 : f 2 ≠ f 3 := fun h => by have := f.injective h; revert this; decide
  rcases t _ h01 with a|a <;> rcases t _ h02 with b|b <;> rcases t _ h03 with c|c
  all_goals first
    | exact n12 (adj_of_share _ _ _ a b d12)
    | exact n13 (adj_of_share _ _ _ a c d13)
    | exact n23 (adj_of_share _ _ _ b c d23)

theorem not3 : ¬ G.Colorable 3 := by
  rintro ⟨C⟩
  have key : ∀ c : Fin 3, (Finset.univ.filter (fun i => C i = c)).card ≤ 17 := by
    intro c
    set S := Finset.univ.filter (fun i => C i = c) with hS
    have h : (S ×ˢ (Finset.univ : Finset Bool)).card ≤ (Finset.range 35).card := by
      refine Finset.card_le_card_of_injOn (fun p => if p.2 then sv p.1 else tv p.1) ?_ ?_
      · intro p _
        simp only [Finset.coe_range, Set.mem_Iio]
        split_ifs
        · exact sv_lt _
        · exact tv_lt _
      · rintro ⟨i, b⟩ hi ⟨j, b'⟩ hj heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        simp only at heq
        by_cases hij : i = j
        · subst hij
          have : b = b' := by
            cases b <;> cases b' <;> simp at heq ⊢
            · exact st_ne _ heq.symm
            · exact st_ne _ heq
          subst this; rfl
        · exfalso
          have hadj : G.Adj i j := by
            refine ⟨hij, ?_⟩
            cases b <;> cases b' <;> simp at heq <;> simp [heq]
          exact C.valid hadj (hi.1.trans hj.1.symm)
    simp [Finset.card_product] at h
    omega
  have hsum : ∑ c : Fin 3, (Finset.univ.filter (fun i => C i = c)).card = 52 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
    simp
  have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => key c)
  simp [Fin.sum_univ_three] at this hsum
  omega

def col4 : List ℕ := [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 2, 3, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0]
def colv : List (List ℕ) := [[0, 0, 1, 0, 1, 2, 2, 0, 2, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 1], [0, 0, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 2, 2, 0, 2, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 1], [0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 0, 2, 1, 0, 1, 2, 0, 2, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 0, 2, 1, 2, 0, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 1, 2, 2], [0, 1, 2, 1, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 0, 2, 2], [0, 1, 2, 1, 2, 0, 0, 1, 0, 1, 2, 0, 2, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 0, 2, 1, 2, 0, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 1, 2, 2], [0, 1, 2, 1, 0, 2, 2, 0, 0, 0, 1, 1, 2, 2, 1, 0, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 0, 2, 1, 2, 0, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 2, 1, 1], [0, 1, 2, 1, 0, 2, 2, 0, 0, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 1], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 0, 2, 1, 1, 2, 0, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 2, 1, 2, 0, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 0, 2, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 1, 0, 2, 0, 0, 2, 1, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 1, 0, 0, 2, 2, 0, 1, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0, 2, 1, 0, 1, 2, 0, 0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 0, 1, 0, 1, 0, 2, 2, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 1, 0, 0, 0, 1, 2, 2, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 1, 0, 0, 0, 1, 2, 2, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 1, 0, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 1, 2, 0, 2, 1, 0, 0, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 1, 0, 0, 2, 2, 0, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 0, 0, 2, 1, 1, 2, 0, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 0, 2, 1, 2, 0, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 1, 0, 0, 1, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 2, 0, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 0, 2, 0, 2, 1, 1, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 0, 2, 2, 0, 1, 1, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 2, 0, 0, 0, 2, 1, 1, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 0, 2, 0, 0, 1, 2, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 1, 2, 1, 0, 0, 2, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 1, 2, 2, 0, 1, 0, 0, 1, 0, 2, 1, 2, 2, 1, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 0, 1, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 2, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 2, 2, 0, 1, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 1, 2, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 0, 0, 1, 1, 0, 2, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 0, 0, 0, 1, 2, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 0, 0, 1, 0, 2, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 2, 0, 0, 0, 1, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 0, 2, 1, 0, 0, 2, 0, 1, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 0, 0, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 0, 0, 2], [0, 1, 2, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1, 1, 2, 0, 2, 0, 0, 1, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 2, 1, 2, 1, 0, 1, 1, 0, 2, 2, 2, 0, 0]]

theorem col4_ok : ∀ i j : Fin 52, G.Adj i j → col4.getD i.val 0 ≠ col4.getD j.val 0 := by decide +kernel
theorem col4_lt : ∀ i : Fin 52, col4.getD i.val 0 < 4 := by decide +kernel
theorem colv_ok : ∀ v i j : Fin 52, G.Adj i j → i ≠ v → j ≠ v →
    (colv.getD v.val []).getD i.val 0 ≠ (colv.getD v.val []).getD j.val 0 := by decide +kernel
theorem colv_lt : ∀ v i : Fin 52, (colv.getD v.val []).getD i.val 0 < 3 := by decide +kernel


def dfs (Il E : List (Fin 52)) : ℕ → List (Fin 52) → Bool
  | 0, _ => false
  | _+1, [] => false
  | k+1, x :: r =>
    if k = 0 then E.contains x
    else (Il.filter (fun y => decide (G.Adj x y))).any
      (fun y => !((x :: r).contains y) && dfs Il E k (y :: x :: r))

theorem dfs_sound (Il E : List (Fin 52)) (f : ℕ → Fin 52) :
    ∀ (k j : ℕ) (r : List (Fin 52)),
      (∀ i, i ≤ k → f (j + i) ∈ Il) →
      (∀ i, i < k → G.Adj (f (j + i)) (f (j + i + 1))) →
      (∀ i i', i ≤ k → i' ≤ k → f (j + i) = f (j + i') → i = i') →
      (∀ i, i ≤ k → f (j + i) ∉ r) →
      f (j + k) ∈ E → dfs Il E (k + 1) (f j :: r) = true := by
  intro k
  induction k with
  | zero =>
    intro j r _ _ _ _ hE
    simpa [dfs] using hE
  | succ k ih =>
    intro j r hI hA hN hR hE
    have e : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
    have key := ih (j + 1) (f j :: r)
      (fun i hi => by rw [e]; exact hI (i + 1) (by omega))
      (fun i hi => by rw [e]; have := hA (i + 1) (by omega); simpa [e, Nat.add_assoc] using this)
      (fun i i' hi hi' h => by
        rw [e, e] at h
        have := hN (i + 1) (i' + 1) (by omega) (by omega) h
        omega)
      (fun i hi => by
        rw [e]
        intro hm
        rcases List.mem_cons.mp hm with hm | hm
        · have := hN (i + 1) 0 (by omega) (by omega) (by simpa using hm)
          omega
        · exact hR (i + 1) (by omega) hm)
      (by rw [e]; simpa [Nat.add_assoc] using hE)
    have hy : f (j + 1) ∈ Il.filter (fun y => decide (G.Adj (f j) y)) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨by simpa using hI 1 (by omega), by simpa using hA 0 (by omega)⟩
    have hnm : f (j + 1) ∉ f j :: r := by
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · have := hN 1 0 (by omega) (by omega) (by simpa using hm)
        omega
      · exact hR 1 (by omega) hm
    have hnot : (f j :: r).contains (f (j + 1)) = false :=
      Bool.eq_false_iff.mpr (by simpa using hnm)
    show dfs Il E (k + 1 + 1) (f j :: r) = true
    simp only [dfs]
    rw [if_neg (by omega)]
    rw [List.any_eq_true]
    exact ⟨f (j + 1), hy, by simp only [hnot, Bool.not_false, Bool.true_and]; exact key⟩


theorem three_st (s t x y z : Fin 52) (hx : x = s ∨ x = t) (hy : y = s ∨ y = t) (hz : z = s ∨ z = t)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all

theorem exit_after (f : ℕ → Fin 52) (X : Fin 52 → Prop) (s t : Fin 52)
    (hadj : ∀ k, k + 1 < 52 → G.Adj (f k) (f (k + 1)))
    (hcl : ∀ x y, X x → G.Adj x y → X y ∨ y = s ∨ y = t)
    (hN : ¬ X (f 51)) (c : ℕ) (hc : c < 52) (hX : X (f c)) :
    ∃ e, c < e ∧ e < 52 ∧ ¬ X (f e) ∧ (f e = s ∨ f e = t) ∧ ∀ k, c ≤ k → k < e → X (f k) := by
  classical
  have hc51 : c < 51 := by
    rcases Nat.lt_or_ge c 51 with h | h
    · exact h
    · exfalso; have : c = 51 := by omega
      subst this; exact hN hX
  have hex : ∃ e, c < e ∧ e < 52 ∧ ¬ X (f e) := ⟨51, hc51, by omega, hN⟩
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2, ?_, ?_⟩
  · have hblock : ∀ k, c ≤ k → k < Nat.find hex → X (f k) := by
      intro k hk1 hk2
      by_cases hkc : k = c
      · subst hkc; exact hX
      · by_contra hk
        exact Nat.find_min hex hk2 ⟨by omega, by omega, hk⟩
    obtain ⟨e', he'⟩ : ∃ e', Nat.find hex = e' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have h1 := hblock e' (by omega) (by omega)
    have h2 := hadj e' (by omega)
    rw [← he'] at h2
    rcases hcl _ _ h1 h2 with h | h | h
    · exact absurd h hs.2.2
    · exact Or.inl h
    · exact Or.inr h
  · intro k hk1 hk2
    by_cases hkc : k = c
    · subst hkc; exact hX
    · by_contra hk
      exact Nat.find_min hex hk2 ⟨by omega, by omega, hk⟩

theorem entry_before (f : ℕ → Fin 52) (X : Fin 52 → Prop) (s t : Fin 52)
    (hadj : ∀ k, k + 1 < 52 → G.Adj (f k) (f (k + 1)))
    (hcl : ∀ x y, X x → G.Adj x y → X y ∨ y = s ∨ y = t)
    (h0 : ¬ X (f 0)) (c : ℕ) (hc : c < 52) (hX : X (f c)) :
    ∃ e, e < c ∧ ¬ X (f e) ∧ (f e = s ∨ f e = t) ∧ ∀ k, e < k → k ≤ c → X (f k) := by
  have := exit_after (fun k => f (51 - k)) X s t
    (fun k hk => by
      have := hadj (51 - (k + 1)) (by omega)
      have e : 51 - (k + 1) + 1 = 51 - k := by omega
      rw [e] at this
      exact this.symm)
    hcl (by simpa using h0) (51 - c) (by omega) (by simpa [show 51 - (51 - c) = c by omega] using hX)
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := this
  refine ⟨51 - e, by omega, h3, h4, ?_⟩
  intro k hk1 hk2
  have := h5 (51 - k) (by omega) (by omega)
  simpa [show 51 - (51 - k) = k by omega] using this

theorem interval (f : ℕ → Fin 52) (X : Fin 52 → Prop) (s t : Fin 52)
    (hinj : ∀ i j, i < 52 → j < 52 → f i = f j → i = j)
    (hadj : ∀ k, k + 1 < 52 → G.Adj (f k) (f (k + 1)))
    (hcl : ∀ x y, X x → G.Adj x y → X y ∨ y = s ∨ y = t)
    (h0 : ¬ X (f 0)) (hN : ¬ X (f 51)) (hne : ∃ c, c < 52 ∧ X (f c)) :
    ∃ a b, a ≤ b ∧ 1 ≤ a ∧ b + 1 < 52 ∧ (∀ k, k < 52 → (X (f k) ↔ a ≤ k ∧ k ≤ b)) ∧
      ((f (a - 1) = s ∧ f (b + 1) = t) ∨ (f (a - 1) = t ∧ f (b + 1) = s)) := by
  obtain ⟨c, hc, hXc⟩ := hne
  obtain ⟨e2, h21, h22, h23, h24, h25⟩ := exit_after f X s t hadj hcl hN c hc hXc
  obtain ⟨e1, h11, h12, h14, h15⟩ := entry_before f X s t hadj hcl h0 c hc hXc
  have d12 : f e1 ≠ f e2 := fun h => by have := hinj _ _ (by omega) (by omega) h; omega
  have hiff : ∀ k, k < 52 → (X (f k) ↔ e1 + 1 ≤ k ∧ k ≤ e2 - 1) := by
    intro k hk
    constructor
    · intro hX
      by_contra hno
      have hk1 : k ≠ e1 := fun h => h12 (h ▸ hX)
      have hk2 : k ≠ e2 := fun h => h23 (h ▸ hX)
      rcases Nat.lt_or_ge k e1 with hlt | hge
      · obtain ⟨e0, g1, g2, g3, g4⟩ := entry_before f X s t hadj hcl h0 k hk hX
        have n01 : f e0 ≠ f e1 := fun h => by have := hinj _ _ (by omega) (by omega) h; omega
        have n02 : f e0 ≠ f e2 := fun h => by have := hinj _ _ (by omega) (by omega) h; omega
        exact three_st s t _ _ _ g3 h14 h24 n01 n02 d12
      · have : e2 < k := by omega
        obtain ⟨e3, g1, g2, g3, g4, g5⟩ := exit_after f X s t hadj hcl hN k hk hX
        have n13 : f e1 ≠ f e3 := fun h => by have := hinj _ _ (by omega) (by omega) h; omega
        have n23 : f e2 ≠ f e3 := fun h => by have := hinj _ _ (by omega) (by omega) h; omega
        exact three_st s t _ _ _ h14 h24 g4 d12 n13 n23
    · rintro ⟨hk1, hk2⟩
      rcases Nat.lt_or_ge c k with hlt | hge
      · exact h25 k (by omega) (by omega)
      · exact h15 k (by omega) (by omega)
  refine ⟨e1 + 1, e2 - 1, by omega, by omega, by omega, hiff, ?_⟩
  have a1 : e1 + 1 - 1 = e1 := by omega
  have a2 : e2 - 1 + 1 = e2 := by omega
  rw [a1, a2]
  rcases h14 with h | h <;> rcases h24 with h' | h'
  · exact absurd (h.trans h'.symm) d12
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) d12


theorem branch_false (f : ℕ → Fin 52)
    (hinj : ∀ i j, i < 52 → j < 52 → f i = f j → i = j)
    (hadj : ∀ k, k + 1 < 52 → G.Adj (f k) (f (k + 1)))
    (hsurj : ∀ v, ∃ k, k < 52 ∧ f k = v)
    (Il : List (Fin 52)) (s t : Fin 52) (hnd : Il.Nodup) (hlen : Il.length = 14)
    (hcl : ∀ x y, x ∈ Il → G.Adj x y → y ∈ Il ∨ y = s ∨ y = t)
    (h0 : f 0 ∉ Il) (h51 : f 51 ∉ Il)
    (hA : ∀ x ∈ Il.filter (fun y => decide (G.Adj y s)),
      dfs Il (Il.filter (fun y => decide (G.Adj y t))) 14 [x] = false)
    (hB : ∀ x ∈ Il.filter (fun y => decide (G.Adj y t)),
      dfs Il (Il.filter (fun y => decide (G.Adj y s))) 14 [x] = false) : False := by
  have hne : ∃ c, c < 52 ∧ f c ∈ Il := by
    cases hIl : Il with
    | nil => rw [hIl] at hlen; simp at hlen
    | cons x _ =>
      obtain ⟨k, hk, hkx⟩ := hsurj x
      exact ⟨k, hk, by rw [hkx]; simp⟩
  obtain ⟨a, b, hab, ha1, hb1, hiff, hfl⟩ := interval f (fun x => x ∈ Il) s t hinj hadj hcl h0 h51 hne
  -- window size
  have hsub : ∀ j, j < b + 1 - a → f (a + j) ∈ Il := fun j hj =>
    (hiff (a + j) (by omega)).2 ⟨by omega, by omega⟩
  have h1 : (Finset.range (b + 1 - a)).card ≤ Il.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun j => f (a + j)) ?_ ?_
    · intro j hj
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      simpa using hsub j hj
    · intro i hi j hj h
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have := hinj _ _ (by omega) (by omega) h
      omega
  have h2 : Il.toFinset.card ≤ (Finset.Icc a b).card := by
    refine Finset.card_le_card_of_surjOn f ?_
    intro v hv
    simp only [Finset.coe_Icc, List.coe_toFinset, Set.mem_setOf_eq] at hv
    obtain ⟨k, hk, hkv⟩ := hsurj v
    refine ⟨k, ?_, hkv⟩
    have := (hiff k hk).1 (by rw [hkv]; exact hv)
    simpa using this
  rw [List.toFinset_card_of_nodup hnd, hlen] at h1 h2
  simp only [Finset.card_range, Nat.card_Icc] at h1 h2
  have hb : b = a + 13 := by omega
  subst hb
  have run : ∀ s' t' : Fin 52, f (a - 1) = s' → f (a + 13 + 1) = t' →
      (∀ x ∈ Il.filter (fun y => decide (G.Adj y s')),
        dfs Il (Il.filter (fun y => decide (G.Adj y t'))) 14 [x] = false) → False := by
    intro s' t' hs' ht' hx
    have hfa : f a ∈ Il.filter (fun y => decide (G.Adj y s')) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨(hiff a (by omega)).2 ⟨le_refl _, by omega⟩, ?_⟩
      have := hadj (a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega, hs'] at this
      exact this.symm
    have hfb : f (a + 13) ∈ Il.filter (fun y => decide (G.Adj y t')) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨(hiff (a + 13) (by omega)).2 ⟨by omega, le_refl _⟩, ?_⟩
      have := hadj (a + 13) (by omega)
      rw [ht'] at this
      exact this
    have := dfs_sound Il (Il.filter (fun y => decide (G.Adj y t'))) f 13 a []
      (fun i hi => (hiff (a + i) (by omega)).2 ⟨by omega, by omega⟩)
      (fun i hi => hadj (a + i) (by omega))
      (fun i i' hi hi' h => by have := hinj _ _ (by omega) (by omega) h; omega)
      (fun i hi => by simp)
      hfb
    have h3 := hx _ hfa
    simp only [Nat.reduceAdd] at this
    rw [h3] at this
    exact Bool.false_ne_true this
  rcases hfl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact run s t e1 e2 hA
  · exact run t s e1 e2 hB


theorem le3 (a : ℕ∞) (h : a < 4) : a ≤ 3 := by
  have h4 : (4:ℕ∞) = 3 + 1 := by norm_num
  rw [h4] at h
  exact (ENat.lt_add_one_iff (by simp)).mp h
theorem le2 (a : ℕ∞) (h : a < 3) : a ≤ 2 := by
  have h4 : (3:ℕ∞) = 2 + 1 := by norm_num
  rw [h4] at h
  exact (ENat.lt_add_one_iff (by simp)).mp h


def I1 : List (Fin 52) := [(0 : Fin 52), (1 : Fin 52), (2 : Fin 52), (3 : Fin 52), (4 : Fin 52), (5 : Fin 52), (6 : Fin 52), (7 : Fin 52), (9 : Fin 52), (11 : Fin 52), (12 : Fin 52), (13 : Fin 52), (14 : Fin 52), (15 : Fin 52)]
def s1 : Fin 52 := 8
def t1 : Fin 52 := 10
theorem nd1 : I1.Nodup := by decide +kernel
theorem len1 : I1.length = 14 := by decide +kernel
theorem cl1 : ∀ x y, x ∈ I1 → G.Adj x y → y ∈ I1 ∨ y = s1 ∨ y = t1 := by decide +kernel
theorem hA1 : ∀ x ∈ I1.filter (fun y => decide (G.Adj y s1)),
    dfs I1 (I1.filter (fun y => decide (G.Adj y t1))) 14 [x] = false := by decide +kernel
theorem hB1 : ∀ x ∈ I1.filter (fun y => decide (G.Adj y t1)),
    dfs I1 (I1.filter (fun y => decide (G.Adj y s1))) 14 [x] = false := by decide +kernel

def I2 : List (Fin 52) := [(16 : Fin 52), (17 : Fin 52), (18 : Fin 52), (19 : Fin 52), (20 : Fin 52), (21 : Fin 52), (22 : Fin 52), (23 : Fin 52), (25 : Fin 52), (27 : Fin 52), (28 : Fin 52), (29 : Fin 52), (30 : Fin 52), (31 : Fin 52)]
def s2 : Fin 52 := 24
def t2 : Fin 52 := 26
theorem nd2 : I2.Nodup := by decide +kernel
theorem len2 : I2.length = 14 := by decide +kernel
theorem cl2 : ∀ x y, x ∈ I2 → G.Adj x y → y ∈ I2 ∨ y = s2 ∨ y = t2 := by decide +kernel
theorem hA2 : ∀ x ∈ I2.filter (fun y => decide (G.Adj y s2)),
    dfs I2 (I2.filter (fun y => decide (G.Adj y t2))) 14 [x] = false := by decide +kernel
theorem hB2 : ∀ x ∈ I2.filter (fun y => decide (G.Adj y t2)),
    dfs I2 (I2.filter (fun y => decide (G.Adj y s2))) 14 [x] = false := by decide +kernel

def I3 : List (Fin 52) := [(32 : Fin 52), (33 : Fin 52), (34 : Fin 52), (35 : Fin 52), (36 : Fin 52), (37 : Fin 52), (38 : Fin 52), (39 : Fin 52), (41 : Fin 52), (43 : Fin 52), (44 : Fin 52), (45 : Fin 52), (46 : Fin 52), (47 : Fin 52)]
def s3 : Fin 52 := 40
def t3 : Fin 52 := 42
theorem nd3 : I3.Nodup := by decide +kernel
theorem len3 : I3.length = 14 := by decide +kernel
theorem cl3 : ∀ x y, x ∈ I3 → G.Adj x y → y ∈ I3 ∨ y = s3 ∨ y = t3 := by decide +kernel
theorem hA3 : ∀ x ∈ I3.filter (fun y => decide (G.Adj y s3)),
    dfs I3 (I3.filter (fun y => decide (G.Adj y t3))) 14 [x] = false := by decide +kernel
theorem hB3 : ∀ x ∈ I3.filter (fun y => decide (G.Adj y t3)),
    dfs I3 (I3.filter (fun y => decide (G.Adj y s3))) 14 [x] = false := by decide +kernel

theorem d12 : ∀ x, x ∈ I1 → x ∈ I2 → False := by decide +kernel
theorem d13 : ∀ x, x ∈ I1 → x ∈ I3 → False := by decide +kernel
theorem d23 : ∀ x, x ∈ I2 → x ∈ I3 → False := by decide +kernel

theorem noHam : ∀ (u v : Fin 52) (p : G.Walk u v), p.IsPath → ∃ w : Fin 52, w ∉ p.support := by
  intro u v p hp
  by_contra hcon
  push_neg at hcon
  have hnd : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = 52 := by
    have h1 : p.support.toFinset = Finset.univ := by
      ext x; simp [hcon x]
    have := List.toFinset_card_of_nodup hnd
    rw [h1] at this
    simpa using this.symm
  let f : ℕ → Fin 52 := fun k => if h : k < p.support.length then p.support[k] else u
  have hf : ∀ k (hk : k < 52), f k = p.support[k]'(by omega) := fun k hk => by
    show (if h : k < p.support.length then p.support[k] else u) = _
    rw [dif_pos (by omega)]
  have hinj : ∀ i j, i < 52 → j < 52 → f i = f j → i = j := by
    intro i j hi hj h
    rw [hf i hi, hf j hj] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  have hadj : ∀ k, k + 1 < 52 → G.Adj (f k) (f (k + 1)) := by
    intro k hk
    rw [hf k (by omega), hf (k + 1) hk]
    exact (p.isChain_adj_support).getElem k (by omega)
  have hsurj : ∀ v, ∃ k, k < 52 ∧ f k = v := by
    intro v
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hcon v)
    exact ⟨k, by omega, by rw [hf k (by omega)]; exact hkv⟩
  by_cases c1 : f 0 ∉ I1 ∧ f 51 ∉ I1
  · exact branch_false f hinj hadj hsurj I1 s1 t1 nd1 len1 cl1 c1.1 c1.2 hA1 hB1
  by_cases c2 : f 0 ∉ I2 ∧ f 51 ∉ I2
  · exact branch_false f hinj hadj hsurj I2 s2 t2 nd2 len2 cl2 c2.1 c2.2 hA2 hB2
  by_cases c3 : f 0 ∉ I3 ∧ f 51 ∉ I3
  · exact branch_false f hinj hadj hsurj I3 s3 t3 nd3 len3 cl3 c3.1 c3.2 hA3 hB3
  have a1 := d12 (f 0)
  have a2 := d13 (f 0)
  have a3 := d23 (f 0)
  have b1 := d12 (f 51)
  have b2 := d13 (f 51)
  have b3 := d23 (f 51)
  simp only [not_and_or, not_not] at c1 c2 c3
  tauto


theorem chi4 : G.chromaticNumber = 4 := by
  have h4 : G.Colorable 4 :=
    ⟨SimpleGraph.Coloring.mk (fun i => (⟨col4.getD i.val 0, col4_lt i⟩ : Fin 4))
      (fun {i j} h => by
        intro e
        exact col4_ok i j h (by simpa using congrArg Fin.val e))⟩
  have hle : G.chromaticNumber ≤ 4 := h4.chromaticNumber_le
  have hge : (4 : ℕ∞) ≤ G.chromaticNumber := by
    by_contra hlt
    rw [not_le] at hlt
    have h3 : G.chromaticNumber ≤ 3 := le3 _ hlt
    exact not3 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h3)
  exact le_antisymm hle hge

theorem span_le (S : Finset (Fin 52)) (hS : ∃ w, w ∉ S) :
    (G.induce (S : Set (Fin 52))).chromaticNumber ≤ 3 := by
  obtain ⟨v, hv⟩ := hS
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  refine ⟨SimpleGraph.Coloring.mk (fun i => (⟨(colv.getD v.val []).getD i.1.val 0, colv_lt v i.1⟩ : Fin 3)) ?_⟩
  intro a b h
  intro e
  have hav : a.1 ≠ v := fun h' => hv (h' ▸ a.2)
  have hbv : b.1 ≠ v := fun h' => hv (h' ▸ b.2)
  exact colv_ok v a.1 b.1 h hav hbv (by simpa using congrArg Fin.val e)

theorem tri_le : (3 : ℕ∞) ≤ (G.induce (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52))).chromaticNumber := by
  by_contra hlt
  rw [not_le] at hlt
  have h2 : (G.induce (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52))).chromaticNumber ≤ 2 := by
    exact le2 _ hlt
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp h2
  have a0 : (0 : Fin 52) ∈ (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52)) := by simp
  have a1 : (1 : Fin 52) ∈ (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52)) := by simp
  have a2 : (2 : Fin 52) ∈ (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52)) := by simp
  have e01 : (G.induce (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52))).Adj ⟨0, a0⟩ ⟨1, a1⟩ := by
    show G.Adj 0 1; decide +kernel
  have e12 : (G.induce (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52))).Adj ⟨1, a1⟩ ⟨2, a2⟩ := by
    show G.Adj 1 2; decide +kernel
  have e02 : (G.induce (({0, 1, 2} : Finset (Fin 52)) : Set (Fin 52))).Adj ⟨0, a0⟩ ⟨2, a2⟩ := by
    show G.Adj 0 2; decide +kernel
  have := C.valid e01
  have := C.valid e12
  have := C.valid e02
  generalize C ⟨0, a0⟩ = p at *
  generalize C ⟨1, a1⟩ = q at *
  generalize C ⟨2, a2⟩ = r at *
  revert p q r; decide

theorem pathSpan_eq : pathSpan G = 3 := by
  unfold pathSpan
  apply le_antisymm
  · apply sSup_le
    rintro q ⟨u, v, p, hp, rfl⟩
    obtain ⟨w, hw⟩ := noHam u v p hp
    exact span_le _ ⟨w, by simpa using hw⟩
  · have hadj01 : G.Adj 0 1 := by decide +kernel
    have hadj12 : G.Adj 1 2 := by decide +kernel
    let p : G.Walk 0 2 := SimpleGraph.Walk.cons hadj01 (SimpleGraph.Walk.cons hadj12 SimpleGraph.Walk.nil)
    have hp : p.IsPath := by
      simp [p, SimpleGraph.Walk.cons_isPath_iff]
    refine le_trans tri_le (le_sSup ⟨0, 2, p, hp, ?_⟩)
    congr! 3
    all_goals (first | (ext x; simp [p]) | skip)
    all_goals (apply Finset.ext; intro x; simp [p])

end ClawP

theorem solution :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (¬ Prove2MeClawPathPerfect.Induces G Prove2MeClawPathPerfect.claw) ∧
      G.chromaticNumber = 4 ∧ Prove2MeClawPathPerfect.pathSpan G = 3 :=
  ⟨52, ClawP.G, ClawP.noclaw, ClawP.chi4, ClawP.pathSpan_eq⟩

