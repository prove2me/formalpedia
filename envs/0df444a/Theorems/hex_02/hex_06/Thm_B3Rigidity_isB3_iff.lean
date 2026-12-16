-- Prove2me | Theorems.hex_02.hex_06.Thm_B3Rigidity_isB3_iff
-- name    : B3Rigidity.isB3_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:16:38.615484+00:00
-- url     : https://prove2.me/theorems/020642ca-79d8-5ae7-b71b-ed7eb48ed5f8
-- title:
--   Equivalent form of the B3 condition
-- statement:
--   For a finite set $A \subseteq \mathbb{Z}$, `B3Rigidity.IsB3 A` holds if and only if any two triples $(x,y,z), (u,v,w) \in A^3$ with $x+y+z = u+v+w$ are permutations of each other, i.e. $A$ is a $B_3$ set in the usual sense (repetitions allowed).
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *A sharp sumset gap for B₃ sets* (2026). We found no earlier statement of the gap theorem in the literature; priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), A sharp sumset gap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.isB3_iff {A : Finset ℤ} : B3Rigidity.IsB3 A ↔
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      x + y + z = u + v + w → List.Perm [x,y,z] [u,v,w] := by sorry
