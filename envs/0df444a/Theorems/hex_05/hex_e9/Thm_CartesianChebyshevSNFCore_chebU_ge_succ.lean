-- Prove2me | Theorems.hex_05.hex_e9.Thm_CartesianChebyshevSNFCore_chebU_ge_succ
-- name    : CartesianChebyshevSNFCore.chebU_ge_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:31:52.700979+00:00
-- url     : https://prove2.me/theorems/05e9b8d1-4913-5258-9342-de12590a0f82
-- title:
--   Cheb U ge succ: Strict positivity of U_k(d + 2) for all d : Nat and k : Nat: U_k(d + 2) >= k + 1
-- statement:
--   Strict positivity of U_k(d + 2) for all d : Nat and k : Nat: U_k(d + 2) >= k + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.chebU_ge_succ` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L95-L118

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.chebU_ge_succ (k d : Nat) : ((k + 1 : Nat) : Int) <= chebU k ((d + 2 : Nat) : Int) := by sorry
