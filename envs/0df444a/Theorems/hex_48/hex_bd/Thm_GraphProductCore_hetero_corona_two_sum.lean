-- Prove2me | Theorems.hex_48.hex_bd.Thm_GraphProductCore_hetero_corona_two_sum
-- name    : GraphProductCore.hetero_corona_two_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:08:51.792492+00:00
-- url     : https://prove2.me/theorems/48bd1081-67f3-56e0-bde7-ba5421a9e9e9
-- title:
--   Hetero corona two sum: 15. Heterogeneous corona total vertex count conservation for two-part attachment
-- statement:
--   15. Heterogeneous corona total vertex count conservation for two-part attachment.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.hetero_corona_two_sum` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L117-L121

theorem GraphProductCore.hetero_corona_two_sum (n1 n2 m1 m2 : Nat) :
    (n1 + n2) + (n1 * m1 + n2 * m2) = n1 * (m1 + 1) + n2 * (m2 + 1) := by sorry
