-- Prove2me | solution 1 for KoszulWordleCore.farkas_dual_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:11:37.49698+00:00
-- url     : https://prove2.me/submissions/d359e4e1-a754-4578-b8e9-f3eaca0c5719

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879
import Theorems.hex_d9.hex_1d.Thm_KoszulWordleCore_sumFinInt_comm
import Theorems.hex_ec.hex_99.Thm_KoszulWordleCore_sumFinInt_mul_left
import Theorems.hex_6a.hex_88.Thm_KoszulWordleCore_sumFinInt_zero

open KoszulWordleCore

theorem solution {m k : Nat}
    (A : Fin m → Fin k → Int) (z w : Fin m → Int)
    (hker : ∀ j : Fin k, sumFinInt (fun i : Fin m => w i * A i j) = 0)
    (hsep : sumFinInt (fun i : Fin m => w i * z i) ≠ 0) :
    ¬ ∃ x : Fin k → Int, ∀ i : Fin m, sumFinInt (fun j : Fin k => A i j * x j) = z i := by
  rintro ⟨x, hx⟩
  apply hsep
  have h1 : sumFinInt (fun i : Fin m => w i * z i) =
      sumFinInt (fun i : Fin m => sumFinInt (fun j : Fin k => w i * (A i j * x j))) := by
    congr 1; funext i
    rw [← hx i, ← sumFinInt_mul_left]
  rw [h1, sumFinInt_comm]
  apply sumFinInt_zero
  intro j
  have hcol : sumFinInt (fun i : Fin m => w i * (A i j * x j)) =
      x j * sumFinInt (fun i : Fin m => w i * A i j) := by
    rw [← sumFinInt_mul_left]
    congr 1; funext i
    calc w i * (A i j * x j)
        = (w i * A i j) * x j := (Int.mul_assoc _ _ _).symm
      _ = x j * (w i * A i j) := Int.mul_comm _ _
  rw [hcol, hker j, Int.mul_zero]
