-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.unionCardFin_take_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:00:01.801537+00:00
-- url     : https://prove2.me/submissions/4e0c3f60-6c09-415c-97a7-ba3d9cd9036f

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp
theorem solution {n : Nat} (S : List (Fin n → Bool))
    (h4 : ∀ e, e ∈ S → countFin n e = 4) :
    unionCardFin S ≤ 4 * S.length := by
  have hmono : ∀ (m : Nat) (f g : Nat → Nat), (∀ i, i < m → f i ≤ g i) → sumNat m f ≤ sumNat m g := by
    intro m f g h
    induction m with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      simp only [sumNat]
      have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have := h k (Nat.lt_succ_self k)
      omega
  have hor : ∀ (p q : Fin n → Bool), countFin n (fun v => p v || q v) ≤ countFin n p + countFin n q := by
    intro p q
    unfold countFin sumFin
    rw [← sumNat_add]
    apply hmono
    intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases h1 : p ⟨i, hi⟩ = true <;> by_cases h2 : q ⟨i, hi⟩ = true <;> simp_all
  have z : ∀ m, sumNat m (fun _ => 0) = 0 := fun m => by rw [sumNat_const]; simp
  induction S with
  | nil => simp [unionCardFin, unionMemFin, countFin, sumFin, z]
  | cons e S ih =>
    have h' : ∀ x, x ∈ S → countFin n x = 4 := fun x hx => h4 x (by simp [hx])
    have he : countFin n e = 4 := h4 e (by simp)
    have e1 : unionMemFin (e :: S) = fun v => e v || unionMemFin S v := by funext v; simp [unionMemFin]
    have := hor e (unionMemFin S)
    specialize ih h'
    unfold unionCardFin at *; rw [e1]; simp only [List.length_cons]; omega
