-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:36:44.787678+00:00
-- url     : https://prove2.me/submissions/5893974a-d0f8-488b-b92f-7aaa3ad1d229

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8
import Theorems.hex_3b.hex_0b.Thm_VariableEvenCompatibleZeroSumCore_elem2_coset_pair_sum

open VariableEvenCompatibleZeroSumCore

theorem solution {α : Type} (G : ElemAbelian2 α)
    (ga gb gc e1 e2 : α) :
    G.add (G.add (G.add (G.add ga e2) (G.add ga (G.add e1 e2)))
                 (G.add (G.add gb e1) (G.add gb (G.add e1 e2))))
          (G.add (G.add gc e1) (G.add gc e2)) = G.zero := by
  rw [elem2_coset_pair_sum G ga e2 (G.add e1 e2)]
  rw [elem2_coset_pair_sum G gb e1 (G.add e1 e2)]
  rw [elem2_coset_pair_sum G gc e1 e2]
  have h1 : G.add e2 (G.add e1 e2) = e1 := by
    rw [G.add_comm e1 e2, ← G.add_assoc, G.add_self, G.zero_add]
  have h2 : G.add e1 (G.add e1 e2) = e2 := by
    rw [← G.add_assoc, G.add_self, G.zero_add]
  rw [h1, h2, G.add_self]
