-- Prove2me | solution 1 for BootstrapPercolationCore.sumFin_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:41:24.000273+00:00
-- url     : https://prove2.me/submissions/cfd3e323-7706-462e-9682-afa8d212d701

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem solution {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => unfold sumFin; omega
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega
