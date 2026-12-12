-- Prove2me | solution 1 for QuantumMarginalMonogamy.tsallis2_ssa_separable_cut_nonnegativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:10:58.563257+00:00
-- url     : https://prove2.me/submissions/4777ad07-cd02-4908-a5b8-5d5289d56739

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H
import Theorems.hex_8b.hex_d9.Thm_QuantumMarginalMonogamy_outerSepSum_nonneg

open QuantumMarginalMonogamy

theorem solution
    (terms : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int)
    (hw : ∀ e ∈ terms, 0 ≤ e.1)
    (hB : ∀ k l, 0 ≤ overlapB k l)
    (hAC : ∀ k l, 0 ≤ asymAC k l) :
    0 ≤ outerSepSum terms overlapB asymAC terms :=
  outerSepSum_nonneg terms terms overlapB asymAC hw hw hB hAC
