-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.rotation_map_conventions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:32:16.151228+00:00
-- url     : https://prove2.me/submissions/8e92e19c-eeab-41bf-91eb-661727472e5f

import Mathlib

namespace RLT136RM

variable {V : Type} {d : ℕ}

/-- `Rot² = id`. -/
theorem rot_involutive (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d) (hr : Function.Involutive r)
    (hf : ∀ j, f (r j) = (f j)⁻¹) (t : V) (j : Fin d) :
    (fun x : V × Fin d => (f x.2 x.1, r x.2)) ((fun x : V × Fin d => (f x.2 x.1, r x.2)) (t, j)) =
      (t, j) := by
  simp only [hf j, hr j, Prod.mk.injEq, and_true]
  simp

/-- The adjacency operator `(Ah)(t) = Σ_j h(f_j t)` is symmetric. -/
theorem adj_symm [Fintype V] (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d) (hr : Function.Involutive r)
    (hf : ∀ j, f (r j) = (f j)⁻¹) (g h : V → ℂ) :
    ∑ t, g t * ∑ j, h (f j t) = ∑ t, h t * ∑ j, g (f j t) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun t j => h t * g (f j t))]
  calc ∑ j, ∑ t, g t * h (f j t) = ∑ j, ∑ s, h s * g (f (r j) s) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hf j, ← Equiv.sum_comp (f j) (fun s => h s * g ((f j)⁻¹ s))]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [mul_comm]
    _ = ∑ j, ∑ s, h s * g (f j s) :=
        Equiv.sum_comp (hr.toPerm r) (fun j => ∑ s, h s * g (f j s))

/-- The lifted rotation rule is an involution when `β(t,j) = β(f_j t, j*)`. -/
theorem lift_rot_involutive (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d) (hr : Function.Involutive r)
    (hf : ∀ j, f (r j) = (f j)⁻¹) (β : V → Fin d → Bool) (hβ : ∀ t j, β t j = β (f j t) (r j))
    (t : V) (b : Bool) (j : Fin d) :
    let R := fun x : (V × Bool) × Fin d =>
      ((f x.2 x.1.1, xor x.1.2 (β x.1.1 x.2)), r x.2)
    R (R ((t, b), j)) = ((t, b), j) := by
  intro R
  simp only [R, hr j, hf j]
  rw [← hβ t j]; simp

/-- Projection to the first coordinate is a label-preserving covering. -/
theorem lift_covering (f : Fin d → Equiv.Perm V) (β : V → Fin d → Bool) (t : V) (b : Bool)
    (j : Fin d) : (f j t, xor b (β t j)).1 = f j ((t, b).1) := rfl

end RLT136RM

theorem solution :
    ∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d),
      Function.Involutive r → (∀ j, f (r j) = (f j)⁻¹) →
      (∀ (t : V) (j : Fin d),
        (fun x : V × Fin d => (f x.2 x.1, r x.2)) ((fun x : V × Fin d => (f x.2 x.1, r x.2)) (t, j)) =
          (t, j)) ∧
      (∀ g h : V → ℂ, ∑ t, g t * ∑ j, h (f j t) = ∑ t, h t * ∑ j, g (f j t)) ∧
      (∀ β : V → Fin d → Bool, (∀ t j, β t j = β (f j t) (r j)) →
        ∀ (t : V) (b : Bool) (j : Fin d),
          (fun x : (V × Bool) × Fin d => ((f x.2 x.1.1, xor x.1.2 (β x.1.1 x.2)), r x.2))
            ((fun x : (V × Bool) × Fin d => ((f x.2 x.1.1, xor x.1.2 (β x.1.1 x.2)), r x.2))
              ((t, b), j)) = ((t, b), j)) := by
  intro V _ d f r hr hf
  exact ⟨fun t j => RLT136RM.rot_involutive f r hr hf t j,
    fun g h => RLT136RM.adj_symm f r hr hf g h,
    fun β hβ t b j => RLT136RM.lift_rot_involutive f r hr hf β hβ t b j⟩
