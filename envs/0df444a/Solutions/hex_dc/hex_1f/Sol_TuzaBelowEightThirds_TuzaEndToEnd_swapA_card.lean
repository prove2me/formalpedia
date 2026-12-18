-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.swapA_card
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:31.852179+00:00
-- url     : https://prove2.me/submissions/abf333d2-13d2-4652-bf3e-316e04fb98a9

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hS : S ⊆ pairedRoots O A) :
    (swapA O A S).card = A.card := by
  have himg_sub : S.image (outerPageOf O A) ⊆ A := by
    intro T hT
    obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hT
    exact outerPageOf_mem (hS hRS)
  have hdisj : Disjoint (A \ S.image (outerPageOf O A)) S := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    have h1 := hAb T (Finset.mem_sdiff.mp hT1).1
    have h3 := blueCount_of_mem (hO.1 T (pairedRoots_subset O A (hS hT2))).card_eq
      (pairedRoots_subset O A (hS hT2))
    omega
  have himg_card : (S.image (outerPageOf O A)).card = S.card :=
    Finset.card_image_of_injOn (fun R₁ h1 R₂ h2 hEq => outerPageOf_inj hO hAb (hS h1) (hS h2) hEq)
  have hle : (S.image (outerPageOf O A)).card ≤ A.card := Finset.card_le_card himg_sub
  rw [swapA, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
    Finset.inter_eq_left.mpr himg_sub, himg_card]
  rw [himg_card] at hle
  omega
