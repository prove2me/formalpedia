-- Prove2me | Theorems.hex_07.hex_35.Thm_GraphProductCore_corona_dim
-- name    : GraphProductCore.corona_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:40:19.869483+00:00
-- url     : https://prove2.me/theorems/0735812c-2cb6-50e9-914a-382dce19e33f
-- title:
--   Corona dim: 1. Corona product G o H dimension balance: n + n*m = n*(m + 1)
-- statement:
--   1. Corona product G o H dimension balance: n + n*m = n*(m + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.corona_dim` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L15-L18

theorem GraphProductCore.corona_dim (n m : Nat) :
    n + n * m = n * (m + 1) := by sorry
