-- Prove2me | solution 1 for GlobalTheory.LevOnto.list_prod_mulSingle
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:39:27.810101+00:00
-- url     : https://prove2.me/submissions/36b20e4b-601b-4b24-99c4-83d4ff45dba4

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {n : ℕ} {G : Fin n → Type*} [∀ i, Monoid (G i)] (x : ∀ i, G i) : ((List.finRange n).map fun i => Pi.mulSingle i (x i)).prod = x := by
  funext j
  rw [Pi.list_prod_apply, List.map_map]
  have : ((fun f : ∀ i, G i => f j) ∘ fun i => Pi.mulSingle i (x i)) = fun i => if i = j then x j else 1 := by
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h, Pi.mulSingle_eq_of_ne' h]
  rw [this]
  have hl : ∀ l : List (Fin n), l.Nodup → j ∈ l → (l.map fun i => if i = j then x j else (1 : G j)).prod = x j := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro hn hj
      rw [List.nodup_cons] at hn
      by_cases h : a = j
      · subst h
        have : ∀ i ∈ t, i ≠ a := fun i hi e => hn.1 (e ▸ hi)
        simp only [List.map_cons, List.prod_cons, if_true]
        rw [List.map_congr_left (g := fun _ => (1 : G a)) (fun i hi => by simp [this i hi]), ]
        simp
      · have : j ∈ t := by simpa [Ne.symm h] using hj
        simp [h, ih hn.2 this]
  exact hl _ (List.nodup_finRange n) (List.mem_finRange j)
