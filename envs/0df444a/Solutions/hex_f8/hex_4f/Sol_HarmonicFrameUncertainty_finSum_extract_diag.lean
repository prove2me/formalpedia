-- Prove2me | solution 1 for HarmonicFrameUncertainty.finSum_extract_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:45:57.036612+00:00
-- url     : https://prove2.me/submissions/401fa0d8-9f71-40a0-af01-51fd2ef91b5e

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    ∀ (n : Nat) (j0 : Fin n) (f : Fin n -> Int),
      finSum n f = f j0 + finSum n (fun i => if i = j0 then 0 else f i) := by
  intro n
  induction n with
  | zero => intro j0; exact j0.elim0
  | succ n ih =>
    intro j0 f
    simp only [finSum]
    by_cases h : j0 = ⟨n, Nat.lt_succ_self n⟩
    · subst h
      have : ∀ i : Fin n, (if i.castSucc = (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) then (0:Int) else f i.castSucc) = f i.castSucc := by
        intro i; rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [this]; simp; omega
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.castSucc = j0 := by
        refine ⟨⟨j0.val, ?_⟩, rfl⟩
        have := j0.isLt; have : j0.val ≠ n := fun e => h (Fin.ext e)
        omega
      rw [ih j (fun i => f i.castSucc)]
      rw [if_neg (Ne.symm h)]
      have : ∀ i : Fin n, (if i.castSucc = j.castSucc then (0:Int) else f i.castSucc) = (if i = j then 0 else f i.castSucc) := by
        intro i; simp [Fin.castSucc_inj]
      simp only [this]; omega
