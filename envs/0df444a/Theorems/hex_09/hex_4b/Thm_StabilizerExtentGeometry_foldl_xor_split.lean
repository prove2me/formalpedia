-- Prove2me | Theorems.hex_09.hex_4b.Thm_StabilizerExtentGeometry_foldl_xor_split
-- name    : StabilizerExtentGeometry.foldl_xor_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:59:47.585332+00:00
-- url     : https://prove2.me/theorems/094bf3e0-9fe4-555f-a849-c5a0569ccee6
-- title:
--   Foldl xor split: Foldl over XOR splits additively over pointwise XOR of two Boolean functions
-- statement:
--   Foldl over XOR splits additively over pointwise XOR of two Boolean functions.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.foldl_xor_split` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L284-L298

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.foldl_xor_split {α : Type} (f g : α → Bool) :
    ∀ (l : List α) (a b : Bool),
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) (xor a b) =
      xor (l.foldl (fun acc x => xor acc (f x)) a) (l.foldl (fun acc x => xor acc (g x)) b) := by sorry
