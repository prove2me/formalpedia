-- Prove2me | solution 1 for HypergraphSreChasm.xorSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:47:10.453367+00:00
-- url     : https://prove2.me/submissions/d886e105-3b11-4724-bf31-e6637292d178

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution {m : Nat} (f : Fin m → Bool) (h : ∀ i, f i = false) :
    xorSum f = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum, h ⟨0, Nat.zero_lt_succ k⟩, Bool.false_xor]
    exact ih (fun i => f i.succ) (fun i => h i.succ)
