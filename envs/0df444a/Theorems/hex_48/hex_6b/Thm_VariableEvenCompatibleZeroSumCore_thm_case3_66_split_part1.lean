-- Prove2me | Theorems.hex_48.hex_6b.Thm_VariableEvenCompatibleZeroSumCore_thm_case3_66_split_part1
-- name    : VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:32:03.888574+00:00
-- url     : https://prove2.me/theorems/486bd2ef-2884-5aa7-92da-9651f58c932a
-- title:
--   Thm case3 66 split part1: Lemma 5.1(a) (Universal 4-Coset (6,6)-Splitting Lemma, first 6-set S_6^(1)):
-- statement:
--   Lemma 5.1(a) (Universal 4-Coset (6,6)-Splitting Lemma, first 6-set S_6^(1)):
--   In any exponent-2 Abelian group, (g_a + (g_a + e1)) + (g_b + (g_b + e2)) + (g_c + (g_c + (e1 + e2))) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part1` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L96-L105

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.thm_case3_66_split_part1 {α : Type} (G : ElemAbelian2 α)
    (ga gb gc e1 e2 : α) :
    G.add (G.add (G.add ga (G.add ga e1)) (G.add gb (G.add gb e2)))
          (G.add gc (G.add gc (G.add e1 e2))) = G.zero := by sorry
