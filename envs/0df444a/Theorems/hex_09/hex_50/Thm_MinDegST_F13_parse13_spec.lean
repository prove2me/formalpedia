-- Prove2me | Theorems.hex_09.hex_50.Thm_MinDegST_F13_parse13_spec
-- name    : MinDegST.F13.parse13_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T18:08:12.868905+00:00
-- url     : https://prove2.me/theorems/09501986-a703-5354-a8b5-0a219823f69f
-- title:
--   Specification of the parser of the component-merging program
-- statement:
--   Given the input $[n,|es|,es,k,|fs|,fs]$ relocated in memory and an empty list heap, `parse13` terminates within $24|es|+34|fs|+30$ steps, stores the forest degree of every vertex, builds the adjacency lists of the graph and of the forest, and loads the positions and sizes of the edge lists into registers.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 13.2

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem parse13_spec {V n H0 B Len : ℕ}
    {k : ℕ} {es fs : List (ℕ × ℕ)} {σ : Regs}
    (lay : Lay V n H0 B Len (input13 n k es fs) σ) (h1 : σ 1 = (B : ℤ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ)
    (hd0 : ∀ v < n, σ (H0 + 2 * n + v) = 0) (hB' : 256 ≤ B) :
    Runs V parse13 σ (fun t σ' => t ≤ 24 * es.length + 34 * fs.length + 30 ∧ PK n H0 σ σ' ∧
      (∀ v < n, σ' (H0 + 2 * n + v) = ((eadj fs v).length : ℤ)) ∧
      Heap n H0 (H0 + 15 * n + 8 + 4 * es.length + 4 * fs.length) (eadj es) (eadj fs) σ' ∧
      σ' 24 = (k : ℤ) ∧ σ' 112 = (fs.length : ℤ) ∧ σ' 133 = (es.length : ℤ) ∧
      σ' 132 = ((B + 3 : ℕ) : ℤ) ∧ σ' 111 = ((B + 5 + 2 * es.length : ℕ) : ℤ) ∧
      (∀ a, H0 + 15 * n + 8 + 4 * es.length + 4 * fs.length ≤ a → σ' a = σ a)) := by sorry

end MinDegST.F13
