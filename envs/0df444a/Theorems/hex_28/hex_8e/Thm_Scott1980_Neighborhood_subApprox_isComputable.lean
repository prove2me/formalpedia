-- Prove2me | Theorems.hex_28.hex_8e.Thm_Scott1980_Neighborhood_subApprox_isComputable
-- name    : Scott1980.Neighborhood.subApprox_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:05.13474+00:00
-- url     : https://prove2.me/theorems/288e3197-8963-5647-938d-63d87df3a99c
-- title:
--   Neighborhood: sub Approx is Computable
-- statement:
--   **Theorem 8.6(c) (Scott 1981, PRG-19), as an `IsComputableMap` statement.** Relative to the
--   function-space presentation `funPresentation P P …` (Theorem 7.5) built from any presentation `P` of
--   `E`, `subApprox` is computable: its neighbourhood relation is the recursively enumerable
--   `¬(consistent m) ∨ ∀ e ∈ decodeList m, ∃ y, …` (a bounded `∀` of an unbounded `∃` of a decidable
--   predicate).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L147-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L147-L177

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}
variable (P : ComputablePresentation E) (gN : ℕ → ℕ)
  (hgN : ∀ c, gN c = 1 ↔
    (stepFun (funListOf P P (decodeList c)) : Set (ApproximableMap E E)).Nonempty)

theorem Scott1980.Neighborhood.subApprox_isComputable
    (incl eq : ℕ → ℕ)
    (hgNp : Nat.Primrec gN)
    (hincl : ∀ s, incl s = 1 ↔ P.X s.unpair.1 ⊆ P.X s.unpair.2) (hinclp : Nat.Primrec incl)
    (heq : ∀ s, eq s = 1 ↔ P.X s.unpair.1 = P.X s.unpair.2) (heqp : Nat.Primrec eq) :
    IsComputableMap
      (funPresentation P P gN incl incl eq hgN hgNp hincl hinclp hincl hinclp heq heqp)
      (funPresentation P P gN incl incl eq hgN hgNp hincl hinclp hincl hinclp heq heqp)
      (subApprox (E := E)) := by sorry
