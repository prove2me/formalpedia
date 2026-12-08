-- Prove2me | Theorems.hex_3d.hex_7e.Thm_RGraphMycielskianSNFCore_coupling_dim_le
-- name    : RGraphMycielskianSNFCore.coupling_dim_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:41:54.097529+00:00
-- url     : https://prove2.me/theorems/3d7eae3b-7d63-582b-9b83-f4163ed7c6cb
-- title:
--   Coupling dim le: 2. Local-global coupling dimension conservation (c <= n - 1 regime):
-- statement:
--   2. Local-global coupling dimension conservation (c <= n - 1 regime):
--       c + ((n - 1) - c) + c = m where c = m - (n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.coupling_dim_le` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L30-L34

theorem RGraphMycielskianSNFCore.coupling_dim_le (n m : Nat) (h1 : n - 1 <= m) (h2 : m - (n - 1) <= n - 1) :
    (m - (n - 1)) + ((n - 1) - (m - (n - 1))) + (m - (n - 1)) = m := by sorry
