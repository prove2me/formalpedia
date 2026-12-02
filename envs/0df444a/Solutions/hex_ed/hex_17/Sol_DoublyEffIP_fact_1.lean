-- Prove2me | solution 1 for DoublyEffIP.fact_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:42:53.649863+00:00
-- url     : https://prove2.me/submissions/23787c41-7257-450d-9e70-43f1c3c56511

import Mathlib
import Definitions.hex_46.hex_c7.Def_DoublyEffIP_Lkt
import Definitions.hex_63.hex_75.Def_DoublyEffIP_augLang
import Definitions.hex_fe.hex_79.Def_DoublyEffIP_expandedBatch

section
set_option autoImplicit false

namespace DoublyEffIP

theorem chk_fact_1 {C : Type*} (step : C → C) (k lam t : ℕ) (hlam : 0 < lam) (hdvd : lam ∣ t)
    (Φ : (Fin k → Fin (lam + 1) → C) → Prop) (x : Fin k → C × C)
    (hx : x ∉ augLang step t lam Φ) (Mstar : Fin k → Fin (lam + 1) → C) :
    ¬ (Φ Mstar ∧
      (∀ i, Mstar i 0 = (x i).1 ∧ Mstar i (Fin.last lam) = (x i).2) ∧
      expandedBatch Mstar ∈ Lkt step (t / lam) (Fin k × Fin lam)) := by
  rintro ⟨hΦ, hends, hL⟩
  apply hx
  have hmid : ∀ i (j : Fin (lam + 1)), Mstar i j = step^[(t / lam) * j.val] (x i).1 := by
    intro i j
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero => simpa using (hends i).1
    | succ n ih =>
      have h1 := hL (i, ⟨n, by omega⟩)
      simp only [expandedBatch, Lt, Set.mem_setOf_eq] at h1
      have h2 := ih (by omega)
      have e1 : (Fin.succ (⟨n, by omega⟩ : Fin lam)) = ⟨n+1, hj⟩ := rfl
      have e2 : (Fin.castSucc (⟨n, by omega⟩ : Fin lam)) = ⟨n, by omega⟩ := rfl
      rw [e1, e2] at h1
      rw [← h1, h2, ← Function.iterate_add_apply]
      congr 1
      ring
  have hMeq : Mstar = midpointMatrix step t lam x := by
    funext i j; exact hmid i j
  have hend : ∀ i, step^[t] (x i).1 = (x i).2 := by
    intro i
    have := hmid i (Fin.last lam)
    rw [(hends i).2] at this
    rw [this]
    simp only [Fin.val_last]
    rw [Nat.div_mul_cancel hdvd]
  refine ⟨fun i => hend i, fun _ => ?_⟩
  rw [← hMeq]; exact hΦ

end DoublyEffIP
end

theorem solution : type_of% @DoublyEffIP.chk_fact_1 := @DoublyEffIP.chk_fact_1
