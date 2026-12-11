-- Prove2me | Theorems.hex_0a.hex_42.Thm_SunflowerBehrendV2_BitVecF2_head_tail_xor_split
-- name    : SunflowerBehrendV2.BitVecF2.head_tail_xor_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:51:09.978278+00:00
-- url     : https://prove2.me/theorems/0a4291ef-4373-59db-a180-a27a9d995608
-- title:
--   Head tail xor split: Theorem 3.1(c): Exact head-tail split matching on (1 + b')-bit vectors:
-- statement:
--   Theorem 3.1(c): Exact head-tail split matching on (1 + b')-bit vectors:
--       splitting into a 1-bit head and b'-bit tail, the full XOR vanishes iff BOTH
--       head XOR vanishes AND tail XOR vanishes.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SunflowerBehrendV2.BitVecF2.head_tail_xor_split` from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L977-L985

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.BitVecF2.head_tail_xor_split {b' : Nat} (h1 h2 : Bool) (t1 t2 : BitVecF2 b') :
    bxor (cons h1 t1) (cons h2 t2) = zero (b' + 1) ↔ (h1 = h2 ∧ t1 = t2) := by sorry
