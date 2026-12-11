-- Prove2me | solution 1 for YMKStringTensions.homological_area_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:04:49.047327+00:00
-- url     : https://prove2.me/submissions/89cbb263-dacb-46d6-8899-9432922c5bfb

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem solution (k : Nat) (cols : List Nat)
    (h : ∀ c, c ∈ cols -> k <= c) :
    k * cols.length <= listSum cols := by
  induction cols with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have hc : k <= c := h c (List.Mem.head _)
    have hcs : k * cs.length <= listSum cs := ih (fun x hx => h x (List.Mem.tail _ hx))
    have hmul : k * (cs.length + 1) = k + k * cs.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    change k * (cs.length + 1) <= c + listSum cs
    rw [hmul]
    exact Nat.add_le_add hc hcs
