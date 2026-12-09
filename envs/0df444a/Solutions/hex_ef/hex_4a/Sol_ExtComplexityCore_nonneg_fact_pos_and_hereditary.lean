-- Prove2me | solution 1 for ExtComplexityCore.nonneg_fact_pos_and_hereditary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:39:27.704464+00:00
-- url     : https://prove2.me/submissions/4181a7a6-c368-4bfb-b781-e289a951d628

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT
import Theorems.hex_7d.hex_b8.Thm_ExtComplexityCore_sumFin_nonneg

open ExtComplexityCore

theorem solution {I J I' J' : Type}
    (S : I → J → Int) (r : Nat) (hfact : HasNonnegFact S r)
    (phi : I' → I) (psi : J' → J) :
    (∀ i j, 0 ≤ S i j) ∧ HasNonnegFact (fun i' j' => S (phi i') (psi j')) r := by
  rcases hfact with ⟨U, V, hU, hV, hS⟩
  refine ⟨?_, ?_⟩
  · intro i j
    rw [hS i j]
    apply sumFin_nonneg
    intro k
    exact Int.mul_nonneg (hU i k) (hV k j)
  · refine ⟨fun i' k => U (phi i') k, fun k j' => V k (psi j'),
            fun i' k => hU (phi i') k, fun k j' => hV k (psi j'),
            fun i' j' => hS (phi i') (psi j')⟩
