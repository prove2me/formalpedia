-- Prove2me | Theorems.hex_29.hex_de.Thm_SunflowerBehrendV2_projLeft_prod
-- name    : SunflowerBehrendV2.projLeft_prod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:49:51.236175+00:00
-- url     : https://prove2.me/theorems/29deff85-6490-59bb-87d4-0067e4f12ed6
-- title:
--   Proj Left prod (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.projLeft_prod` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L512-L530

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.projLeft_prod {U : Nat} {A B : List Nat} (hA : ∀ x ∈ A, x < U) :
    projLeft U (A ++ shiftSet U B) = A := by sorry
