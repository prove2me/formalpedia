-- Prove2me | solution 1 for GroupIsoDepth.LowerBounds.lemma_5_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T03:43:49.419+00:00
-- url     : https://prove2.me/submissions/c37f8d3c-2222-4f62-ab75-06eb2378b44d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bd.hex_d4.Def_LiftSAParity_CNF
import Definitions.hex_5b.hex_b3.Def_GroupIsoDepth_LowerBounds_CayleyTables
import Definitions.hex_de.hex_5f.Def_GroupIsoDepth_LowerBounds_MatrixGroup
import Definitions.hex_d4.hex_60.Def_GroupIsoDepth_LowerBounds_RowCubes
import Theorems.hex_df.hex_83.Thm_GroupIsoDepth_LowerBounds_proposition_5_5

set_option linter.unusedVariables false

namespace GI58
open LiftSAParity GroupIsoDepth.LowerBounds

/-- Solutions of a family of affine equations in one row form an affine subspace. -/
def solSub {k : ℕ} (P : (Fin k → ZMod 2) → ZMod 2 → ZMod 2 → Prop)
    (E : Finset ((Fin k → ZMod 2) × ZMod 2 × ZMod 2)) :
    AffineSubspace (ZMod 2) (Fin k → ZMod 2) where
  carrier := {x | ∀ e ∈ E, e.2.1 + ∑ i, e.1 i * x i = e.2.2}
  smul_vsub_vadd_mem' := by
    intro c p1 p2 p3 h1 h2 h3 e he
    have e1 := h1 e he; have e2 := h2 e he; have e3 := h3 e he
    have hs : ∑ i, e.1 i * (c • (p1 -ᵥ p2) +ᵥ p3) i =
        c * ∑ i, e.1 i * p1 i - c * ∑ i, e.1 i * p2 i + ∑ i, e.1 i * p3 i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs]
    linear_combination c * e1 - c * e2 + e3

lemma bool_ne (x b : Bool) :
    x ≠ b ↔ ((x.toNat : ℕ) : ZMod 2) = (((!b).toNat : ℕ) : ZMod 2) := by
  cases x <;> cases b <;> decide

theorem main (h55 : ∀ k : ℕ,
    (∀ r : ℕ, r ≤ k →
      (∀ v : PairVar (4 ^ k), ∃ j : Fin k, ∃ a : Fin k → ZMod 2, ∃ c : ZMod 2,
        ∀ M : Matrix (Fin k) (Fin k) (ZMod 2),
          (((pairBits M (Ir0 k r) v).toNat : ℕ) : ZMod 2) = c + ∑ i : Fin k, a i * M j i)))
    (r k : ℕ) (hrk : r ≤ k) (C : Clause (PairVar (4 ^ k))) :
    ∃ A : Fin k → AffineSubspace (ZMod 2) (Fin k → ZMod 2),
      {M : Matrix (Fin k) (Fin k) (ZMod 2) | Falsifies (pairBits M (Ir0 k r)) C} = rowCube A := by
  classical
  choose J a c hJ using h55 k r hrk
  let E : Fin k → Finset ((Fin k → ZMod 2) × ZMod 2 × ZMod 2) := fun j =>
    (C.filter (fun l => J l.1 = j)).image
      (fun l => (a l.1, c l.1, (((!l.2).toNat : ℕ) : ZMod 2)))
  refine ⟨fun j => solSub (fun _ _ _ => True) (E j), ?_⟩
  ext M
  simp only [Set.mem_setOf_eq, Falsifies, rowCube]
  constructor
  · intro h j e he
    simp only [E, Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨l, ⟨hl, hj⟩, rfl⟩ := he
    have := (bool_ne _ _).mp (h l hl)
    rw [hJ] at this
    rw [← hj]; exact this
  · intro h l hl
    rw [bool_ne, hJ]
    have := h (J l.1) (a l.1, c l.1, (((!l.2).toNat : ℕ) : ZMod 2)) (by
      simp only [E, Finset.mem_image, Finset.mem_filter]
      exact ⟨l, ⟨hl, rfl⟩, rfl⟩)
    exact this

end GI58

open LiftSAParity GroupIsoDepth.LowerBounds in
theorem solution (r k : ℕ) (hrk : r ≤ k) (C : Clause (PairVar (4 ^ k))) :
    ∃ A : Fin k → AffineSubspace (ZMod 2) (Fin k → ZMod 2),
      {M : Matrix (Fin k) (Fin k) (ZMod 2) | Falsifies (pairBits M (Ir0 k r)) C} = rowCube A :=
  GI58.main (fun k r hr => ((proposition_5_5 k).2.2 r hr).2) r k hrk C

