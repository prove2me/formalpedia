-- Prove2me | solution 1 for KeychainProblem.padded_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:16:09.570894+00:00
-- url     : https://prove2.me/submissions/0b44724d-99a8-4c7d-a7b8-8bef6d2eebdc

import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

open KeychainProblem

private def liftPerm {n : ℕ} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :=
  ((finSuccEquiv' p).trans e.optionCongr).trans (finSuccEquiv' p).symm

private theorem lift_at {n : ℕ} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    liftPerm p e p = p := by simp [liftPerm]

private theorem lift_other {n : ℕ} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm p e (p.succAbove i) = p.succAbove (e i) := by simp [liftPerm]

private theorem compress {n : ℕ} (p : Fin (n+1)) (e : Equiv.Perm (Fin (n+1))) :
    ∃ d : Equiv.Perm (Fin n), ∀ i, (e p).succAbove (d i) = e (p.succAbove i) := by
  let g := e.subtypeEquiv (p := fun x => x ≠ p) (q := fun x => x ≠ e p)
    (fun a => not_congr e.injective.eq_iff.symm)
  refine ⟨((finSuccAboveEquiv p).trans g).trans (finSuccAboveEquiv (e p)).symm, fun i => ?_⟩
  exact congrArg Subtype.val ((finSuccAboveEquiv (e p)).apply_symm_apply (g (finSuccAboveEquiv p i)))

theorem solution (n : ℕ) (M : Fin n → Fin n → Bool)
    (A : Fin (n+1) → Fin (n+1) → Bool)
    (hrow : ∀ j, A 0 j = true) (hcol : ∀ i, A i (Fin.last n) = true)
    (hbody : ∀ l r : Fin n, A r.succ l.castSucc = !M l r) :
    DFBPYes M ↔ PermEquivFullUpper A := by
  constructor
  · rintro ⟨L,R,h⟩
    refine ⟨liftPerm 0 R.symm, liftPerm (Fin.last n) L.symm, ?_⟩
    intro i j
    refine Fin.succAboveCases 0 ?_ (fun r => ?_) i
    · intro _
      rw [lift_at, hrow]
    · refine Fin.succAboveCases (Fin.last n) ?_ (fun l => ?_) j
      · intro _
        rw [lift_at, hcol]
      · intro hrl
        rw [lift_other, lift_other, Fin.succAbove_zero, Fin.succAbove_last,hbody]
        cases hM : M (L.symm l) (R.symm r) with
        | false => rfl
        | true =>
          have hlr := h _ _ hM
          simp at hlr
          simp only [Fin.succAbove_last, Fin.succAbove_zero, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hrl hlr
          omega
  · rintro ⟨ρ,γ,hu⟩
    obtain ⟨R,hR⟩ := compress 0 ρ.symm
    obtain ⟨L,hL⟩ := compress (Fin.last n) γ.symm
    refine ⟨L,R,fun l r he => ?_⟩
    have hlt : γ.symm l.castSucc < ρ.symm r.succ := by
      by_contra! hle
      have := hu _ _ hle
      simp [hbody,he] at this
    have hx := hR r
    have hy := hL l
    rw [Fin.succAbove_zero] at hx
    rw [Fin.succAbove_last] at hy
    rw [← hx, ← hy] at hlt
    unfold Fin.succAbove at hlt
    split at hlt <;> split at hlt <;> simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢ <;> omega
