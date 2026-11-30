-- Prove2me | Theorems.hex_26.hex_a4.Thm_WeightedThreeSetPacking_Main_tongXu_polytime
-- name    : WeightedThreeSetPacking.Main.tongXu_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:06:22.446526+00:00
-- url     : https://prove2.me/theorems/26a48a9d-3b56-4474-ab92-b30e00dba1b1
-- title:
--   The Tong–Xu algorithm runs in polynomial time
-- statement:
--   The two-phase algorithm with its polynomial wrapper (Algorithms 1–2 of Tong and Xu, published as `tongXuAlgorithm`) is computable by a Turing machine in polynomial time. The input is encoded as a Boolean string with self-delimiting binary integers, and so is the output.
--
--   Formally, there is a single multi-stack Turing machine and a single polynomial $p$ such that, for every weighted 3-set packing input $I$ with positive rational weights, the machine started on the encoding of $I$ halts within $p(\|I\|)$ steps with the encoding of the algorithm's output on its output stack. Here $\|I\|$ denotes the encoding length of $I$.
--
--   This is the computational half of Theorem 1.1. Its source argument has three parts:
--
--   1. scaling the weights to integers bounded polynomially in $n$;
--   2. bounding the number of square-improving iterations by $n^5/(\alpha-1)^2$;
--   3. enumerating the $n^{3s_0+O(1)}$ candidate exchanges of the constant radius $s_0$.
--
--   **Formalization Note** Uses Mathlib's `Turing.TM2ComputableInPolyTime` with the encoders `encodeInput`/`encodeOutput` of the mission's input definition.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, §4.3, proof of the polynomial-time implementation in Theorem 1.1, pp. 25–26; Algorithm 2, p. 25

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm

namespace WeightedThreeSetPacking.Main

/-- Tong and Xu, arXiv:2610.10036v1, §4.3, pp. 25–26 (polynomial-time implementation). -/
theorem tongXu_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput tongXuAlgorithm) := by sorry

end WeightedThreeSetPacking.Main
