-- Prove2me | solution 2 for SetColoringErdosGyarfasSharp.unionCardFin_take_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:40:11.56994+00:00
-- url     : https://prove2.me/submissions/70050b62-4f1d-412f-b4af-46b18be8e8c2

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_5f.hex_3e.Thm_SetColoringErdosGyarfasSharp_unionCardFin_cons_le

open SetColoringErdosGyarfasSharp

theorem solution {n : Nat} (S : List (Fin n → Bool))
    (h4 : ∀ e, e ∈ S → countFin n e = 4) :
    unionCardFin S ≤ 4 * S.length := by
  induction S with
  | nil =>
    unfold unionCardFin countFin unionMemFin sumFin
    rw [sumNat_congr n _ (fun _ => 0) (fun i hi => by simp [hi]), sumNat_const, Nat.mul_zero]
    exact Nat.zero_le _
  | cons e rest ih =>
    have h1 := unionCardFin_cons_le e rest
    have he := h4 e (List.Mem.head rest)
    have hr := ih (fun f hf => h4 f (List.Mem.tail e hf))
    simp only [List.length_cons]
    omega
