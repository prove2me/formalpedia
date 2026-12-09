-- Prove2me | solution 1 for HKOT23.FiniteSampler.batch_seed_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:56:51.491927+00:00
-- url     : https://prove2.me/submissions/aa818469-e38e-4ce3-904f-01ff8cdc08bf

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem solution (m L h : ℕ) :
    ∃ (seed : Qubits (m*L*h) ≃ (Fin m → Qubits (L*h)))
      (loc : Fin m → Fin L → Fin h ↪ Fin (m*L*h)),
      (∀ r j t i, seed r j (finProdFinEquiv (t,i)) = r (loc j t i)) ∧
      (∀ j t i j' t' i', loc j t i = loc j' t' i' → j=j' ∧ t=t' ∧ i=i') := by
  let e : Fin m × Fin (L*h) ≃ Fin (m*L*h) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_assoc m L h).symm)
  let seed : Qubits (m*L*h) ≃ (Fin m → Qubits (L*h)) :=
    { toFun := fun r j i => r (e (j,i))
      invFun := fun r k => r (e.symm k).1 (e.symm k).2
      left_inv := by
        intro r
        funext k
        exact congrArg r (e.apply_symm_apply k)
      right_inv := by
        intro r
        funext j i
        change r (e.symm (e (j,i))).1 (e.symm (e (j,i))).2 = _
        rw [Equiv.symm_apply_apply] }
  let loc (j : Fin m) (t : Fin L) : Fin h ↪ Fin (m*L*h) :=
    ⟨fun i => e (j,finProdFinEquiv (t,i)),
      fun _ _ H => congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.snd (e.injective H)))⟩
  refine ⟨seed,loc,fun _ _ _ _ => rfl,?_⟩
  intro j t i j' t' i' H
  have E := e.injective H
  have E' := finProdFinEquiv.injective (congrArg Prod.snd E)
  exact ⟨congrArg Prod.fst E,congrArg Prod.fst E',congrArg Prod.snd E'⟩
