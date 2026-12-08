-- Prove2me | Theorems.hex_28.hex_66.Thm_BootstrapPercolationCore_halfspace_unique_entry_direction
-- name    : BootstrapPercolationCore.halfspace_unique_entry_direction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:40:44.1859+00:00
-- url     : https://prove2.me/theorems/28662e47-9af5-5a3b-a0b8-35871936fa60
-- title:
--   Halfspace unique entry direction: Theorem 3 (Universal Half-Space r-Closedness on Z^d for Every Threshold r >= 2):
-- statement:
--   Theorem 3 (Universal Half-Space r-Closedness on Z^d for Every Threshold r >= 2):
--       Consider any point x : Fin d -> Int outside the half-space {z | z 0 <= M} (so x 0 > M).
--       Among all lattice nearest neighbours y differing from x by +-1 in a single coordinate c,
--       at most ONE neighbour (c = 0, step -1, when x 0 = M + 1) can satisfy y 0 <= M:
--       every neighbour along any other coordinate c != 0 or step +1 preserves y 0 > M!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BootstrapPercolationCore.halfspace_unique_entry_direction` from `lean/BootstrapPercolationCore.lean` (`ARR-2026-6J82K19XZT9GTR9V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation", AIRR.SCIENCE record ARR-2026-6J82K19XZT9GTR9V, https://airr.science/papers/ARR-2026-6J82K19XZT9GTR9V/ (DOI: 10.5281/zenodo.24651593) â€” lean/BootstrapPercolationCore.lean#L123-L143

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem BootstrapPercolationCore.halfspace_unique_entry_direction {d : Nat} (x : Fin d → Int) (c0 : Fin d) (M : Int)
    (hout : M < x c0) :
    ∀ (c : Fin d) (delta : Int), (delta = 1 ∨ delta = -1) →
      (let y := fun i => if i = c then x i + delta else x i
       y c0 ≤ M → c = c0 ∧ delta = -1 ∧ x c0 = M + 1) := by sorry
