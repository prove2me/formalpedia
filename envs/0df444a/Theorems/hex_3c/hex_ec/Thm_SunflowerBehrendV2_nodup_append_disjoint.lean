-- Prove2me | Theorems.hex_3c.hex_ec.Thm_SunflowerBehrendV2_nodup_append_disjoint
-- name    : SunflowerBehrendV2.nodup_append_disjoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:49:22.284189+00:00
-- url     : https://prove2.me/theorems/3cec1cb1-b398-506a-b64a-c9a6c6bdef31
-- title:
--   Nodup append disjoint (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.nodup_append_disjoint` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L421-L431

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.nodup_append_disjoint {A B : List Nat} (hA : NoDup A) (hB : NoDup B)
    (hdisj : ∀ x ∈ A, x ∉ B) : NoDup (A ++ B) := by sorry
