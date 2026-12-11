-- Prove2me | Theorems.hex_41.hex_64.Thm_SunflowerBehrendV2_two_head_ie_false_tie_cancellation
-- name    : SunflowerBehrendV2.two_head_ie_false_tie_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:51:18.226004+00:00
-- url     : https://prove2.me/theorems/4164fcaf-2743-5f3d-bf79-a33b9a4b77d9
-- title:
--   Two head ie false tie cancellation (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.two_head_ie_false_tie_cancellation` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L1011-L1038

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.two_head_ie_false_tie_cancellation {α β : Type}
    (I0 : List α) (I1 : List β) (isTrue0 : α → Bool) (isTrue1 : β → Bool) :
    let n0 := I0.length
    let n1 := I1.length
    let t0 := (I0.filter isTrue0).length
    let f0 := (I0.filter (fun x => !isTrue0 x)).length
    let t1 := (I1.filter isTrue1).length
    let f1 := (I1.filter (fun y => !isTrue1 y)).length
    t0 + f0 = n0 ∧ t1 + f1 = n1 ∧
    n0 * n1 = f0 * f1 + t0 * n1 + f0 * t1 ∧
    n0 * n1 - f0 * f1 = t0 * n1 + f0 * t1 ∧
    (n0 * n1 - f0 * f1) + t0 * t1 = t0 * n1 + n0 * t1 := by sorry
