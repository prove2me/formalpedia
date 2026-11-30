-- Prove2me | solution 1 for ThreeSumFuture.hankel_support_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:50:00.313779+00:00
-- url     : https://prove2.me/submissions/333106b1-13f0-44b3-9a93-f12c299bb282

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open Matrix
open scoped BigOperators Matrix

set_option maxHeartbeats 200000

theorem solution (A : Finset ℤ) (w : ℤ → ℤ) (hw : ∀ s ∈ A, 0 < w s)
    (a : ℤ) (d : ℕ) :
    let H (u : ℤ → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
      fun i j => ∑ s ∈ A, u s * s ^ (i.val + j.val)
    ((H w).det ≠ 0 ↔ d ≤ A.card) ∧
      ((H (fun s => w s * (s-a)^2)).det ≠ 0 ↔ d ≤ (A.erase a).card) := by
  classical
  let hank (B : Finset ℤ) (u : ℤ → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
    fun i j => ∑ s ∈ B, u s * s^(i.val + j.val)
  have test (B : Finset ℤ) (u : ℤ → ℤ) (hu : ∀ s ∈ B, 0 < u s) :
      (hank B u).det ≠ 0 ↔ d ≤ B.card := by
    let X : Matrix (↥B) (Fin d) ℤ := fun s i => s.val ^ i.val
    let D : Matrix (↥B) (↥B) ℤ := diagonal (fun s => u s.val)
    have factor : hank B u = Xᵀ * D * X := by
      ext i j
      change (∑ s ∈ B, u s * s ^ (i.val + j.val)) = ∑ s : ↥B, (Xᵀ * D) i s * X s j
      rw [← Finset.sum_attach B]
      apply Finset.sum_congr rfl
      intro s _
      rw [show (Xᵀ * D) i s = Xᵀ i s * u s.val from Matrix.mul_diagonal _ _ _ _]
      change u s.val * s.val ^ (i.val+j.val) = (s.val ^ i.val*u s.val)*s.val ^ j.val
      rw [pow_add]
      ring
    constructor
    · intro hn
      have hr := Matrix.rank_of_det_ne_zero hn
      have hle : (hank B u).rank ≤ Fintype.card ↥B := by
        rw [factor]
        exact (Matrix.rank_mul_le_left (Xᵀ * D) X).trans (Xᵀ * D).rank_le_card_width
      rw [hr, Fintype.card_fin, Fintype.card_coe] at hle
      exact hle
    · intro hlarge hz
      obtain ⟨z, hne, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
      have eqsum : ∑ s : ↥B, u s.val * (X *ᵥ z) s ^ 2 = 0 := by
        calc
          _ = (X *ᵥ z) ⬝ᵥ (D *ᵥ (X *ᵥ z)) := by
            unfold dotProduct
            apply Finset.sum_congr rfl
            intro s _
            rw [show (D *ᵥ (X *ᵥ z)) s = u s.val * (X *ᵥ z) s from Matrix.mulVec_diagonal _ _ _]
            ring
          _ = z ⬝ᵥ ((hank B u) *ᵥ z) := by
            rw [factor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec z Xᵀ (D *ᵥ (X *ᵥ z)), Matrix.vecMul_transpose]
          _ = 0 := by rw [hzero]; simp
      have hx (s : ↥B) : (X *ᵥ z) s = 0 := by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun (b : ↥B) _ =>
          mul_nonneg (hu b.val b.property).le (sq_nonneg ((X *ᵥ z) b)))).mp eqsum s (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hu _ s.property)))
      obtain ⟨sel⟩ : Nonempty (Fin d ↪ ↥B) := Function.Embedding.nonempty_of_card_le
        (by simpa only [Fintype.card_fin, Fintype.card_coe] using hlarge)
      let v : Fin d → ℤ := fun i => (sel i).val
      have hv : Function.Injective v := fun i j h => sel.injective (Subtype.ext h)
      have hsq : Matrix.vandermonde v *ᵥ z = 0 := funext fun i => hx (sel i)
      exact hne (Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv) hsq)
  let w' := fun s => w s * (s-a)^2
  have hsame : hank A w' = hank (A.erase a) w' := by
    ext i j
    by_cases ha : a ∈ A
    · exact (by simpa [hank, w'] using
        (Finset.sum_erase_add A (fun s => w' s * s ^ (i.val+j.val)) ha).symm)
    · rw [Finset.erase_eq_of_notMem ha]
  change ((hank A w).det ≠ 0 ↔ _) ∧ ((hank A w').det ≠ 0 ↔ _)
  rw [hsame]
  refine ⟨test A w hw, test _ w' ?_⟩
  intro s hs
  obtain ⟨hsne, hsm⟩ := Finset.mem_erase.mp hs
  exact mul_pos (hw s hsm) (sq_pos_of_ne_zero (sub_ne_zero.mpr hsne))
