-- Prove2me | solution 1 for Domain.Recursive.REPred.of_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:49:15.832545+00:00
-- url     : https://prove2.me/submissions/14e55bcd-f4e3-4cb2-877c-754471d40cd5

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
namespace REPred
theorem _root_.solution {p q : ℕ → Prop} (h : ∀ n, q n ↔ p n) (hp : REPred p) : REPred q := by
  obtain ⟨r, hr, hre⟩ := hp
  exact ⟨r, hr, fun n => (h n).trans (hre n)⟩
end REPred
end Domain.Recursive
