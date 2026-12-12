-- Prove2me | solution 2 for HarmonicFrameUncertainty.finSum_extract_diag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:46:23.145081+00:00
-- url     : https://prove2.me/submissions/3ad5321e-5b0d-4eb1-a2db-27228cf8e1c5

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    ∀ (n : Nat) (j0 : Fin n) (f : Fin n -> Int),
      finSum n f = f j0 + finSum n (fun i => if i = j0 then 0 else f i)
  | 0, j0, _ => Fin.elim0 j0
  | n + 1, j0, f => by
    simp only [finSum]
    by_cases hlast : j0 = ⟨n, Nat.lt_succ_self n⟩
    · subst hlast
      simp only [ite_true, Int.add_zero]
      have hne : ∀ i : Fin n, i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro i heq
        have hv : i.val = n := congrArg Fin.val heq
        omega
      have heqSum : finSum n (fun i => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then 0 else f i.castSucc) =
          finSum n (fun i => f i.castSucc) := by
        congr 1; funext i; simp [hne i]
      rw [heqSum, Int.add_comm]
    · have hjlt : j0.val < n := by
        have hlt := j0.isLt
        have hne : j0.val ≠ n := by
          intro hv
          apply hlast
          exact Fin.ext hv
        omega
      let j0' : Fin n := ⟨j0.val, hjlt⟩
      have hj0eq : j0'.castSucc = j0 := Fin.ext rfl
      have hneLast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j0 := fun h => hlast h.symm
      simp only [hneLast, ite_false]
      have ih := solution n j0' (fun i => f i.castSucc)
      have hsub : (fun i : Fin n => if i.castSucc = j0 then 0 else f i.castSucc) =
          (fun i : Fin n => if i = j0' then 0 else f i.castSucc) := by
        funext i
        by_cases hi : i = j0'
        · subst hi
          simp [hj0eq]
        · have hi' : i.castSucc ≠ j0 := by
            intro h
            apply hi
            have hv : i.val = j0.val := congrArg Fin.val h
            exact Fin.ext hv
          simp [hi, hi']
      rw [hsub, ih, hj0eq]
      omega
