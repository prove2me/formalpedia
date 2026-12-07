-- Prove2me | Theorems.hex_3c.hex_66.Thm_MindUpload_ShardErasure_sharpMixedAlphabetOneErasure
-- name    : MindUpload.ShardErasure.sharpMixedAlphabetOneErasure
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T10:37:06.024276+00:00
-- url     : https://prove2.me/theorems/3c660153-0e99-5c30-8efa-c8ba0bb807c4
-- title:
--   Exact distinguishable model count with one missing mixed-alphabet shard check
-- statement:
--   The Distributed Mind Uploading prototype uses separate computations and compares outputs from synthetic models. Consider a separate, idealized benchmark-design problem: each model in a finite library is assigned a signature from $q+1$ discrete checks. The special check has $Q>0$ possible results and the other checks have $a_1,\ldots,a_q$ possible results, with $0\le a_i\le Q$. Two different models must remain distinguishable if any one check is unavailable and its index is known. Outcomes at all other coordinates are read exactly.
--
--   Prove that a library of size $m$ admits such a signature assignment if and only if
--   $$
--   m\le\prod_{i=1}^q a_i.
--   $$
--   Each check result is an integer from zero up to, but not including, its alphabet size. The empty product is one. An alphabet of size zero prevents assigning a signature to any nonempty library. In the formal statement the special check is coordinate zero.
--
--   This is a capacity statement for designable signatures, not for a fixed collection of scientific checks which may not realize the optimal signatures. It does not cover a wrong but present report, an unmarked missing index, or independently verifying the truth of the outputs.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

namespace MindUpload.ShardErasure

theorem sharpMixedAlphabetOneErasure (q m Q : ℕ) (a : Fin q → ℕ)
    (hQ : 0 < Q) (ha : ∀ i, a i ≤ Q) :
    (∃ code : Fin m → Fin (q + 1) → ℕ,
      (∀ x, code x 0 < Q) ∧
      (∀ x i, code x i.succ < a i) ∧
      (∀ (j : Fin (q + 1)) (x y : Fin m),
        (∀ k, k ≠ j → code x k = code y k) → x = y)) ↔
      m ≤ ∏ i, a i := by sorry

end MindUpload.ShardErasure
