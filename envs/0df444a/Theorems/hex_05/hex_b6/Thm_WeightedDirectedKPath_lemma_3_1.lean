-- Prove2me | Theorems.hex_05.hex_b6.Thm_WeightedDirectedKPath_lemma_3_1
-- name    : WeightedDirectedKPath.lemma_3_1
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T15:29:42.842761+00:00
-- url     : https://prove2.me/theorems/05b6eae6-e4df-54c3-a912-fdb4f174ab7b
-- title:
--   Lemma 3.1 — the extension and disjointness matrices commute
-- statement:
--   Over an additively idempotent semiring, adjoining a specified element on the left of the disjointness matrix equals multiplying by the transposed extension matrix on the right.
-- source:
--   Jesper Nederlof, arXiv:2512.08583, §§1–3. https://arxiv.org/abs/2512.08583 Lemma 3.1.

import Definitions.hex_be.hex_31.Def_WeightedDirectedKPath_Interfaces

namespace WeightedDirectedKPath

theorem lemma_3_1 :
    ∀ (S : Type*) [Semiring S], (∀ x : S, x + x = x) →
      ∀ (n k : ℕ), k ≤ n → ∀ e : Fin n,
        extend S e * disjointMatrix S n k =
          disjointMatrix S n k * (extend S e).transpose := by sorry

end WeightedDirectedKPath
