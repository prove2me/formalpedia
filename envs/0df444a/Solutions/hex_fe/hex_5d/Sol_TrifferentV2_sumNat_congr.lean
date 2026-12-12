-- Prove2me | solution 1 for TrifferentV2.sumNat_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:27:52.499315+00:00
-- url     : https://prove2.me/submissions/37ff0590-7e8b-456e-a2c6-1d2adb2f5c13

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
