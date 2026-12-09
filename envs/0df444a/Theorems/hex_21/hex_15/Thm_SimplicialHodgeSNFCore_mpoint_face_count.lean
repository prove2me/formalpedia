-- Prove2me | Theorems.hex_21.hex_15.Thm_SimplicialHodgeSNFCore_mpoint_face_count
-- name    : SimplicialHodgeSNFCore.mpoint_face_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:09:40.788808+00:00
-- url     : https://prove2.me/theorems/211512c6-57d0-59fb-bc4a-56019e2a9958
-- title:
--   Mpoint face count: Face count of m-point join E_m * Delta in dimension k: f_k + m * f_{k-1}
-- statement:
--   Face count of m-point join E_m * Delta in dimension k: f_k + m * f_{k-1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.mpoint_face_count` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L33-L37

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.mpoint_face_count (m fk fkm1 : Nat) (hm : 2 <= m) :
    fkm1 + fk + (m - 2) * fkm1 + fkm1 = fk + m * fkm1 := by sorry
