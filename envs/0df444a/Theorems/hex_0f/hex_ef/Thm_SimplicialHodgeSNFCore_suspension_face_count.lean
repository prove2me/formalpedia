-- Prove2me | Theorems.hex_0f.hex_ef.Thm_SimplicialHodgeSNFCore_suspension_face_count
-- name    : SimplicialHodgeSNFCore.suspension_face_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:07:29.239166+00:00
-- url     : https://prove2.me/theorems/0fef922c-ce76-5bc9-b70f-397c9c5b90e0
-- title:
--   Suspension face count: Suspension specialization (m = 2): f_{k-1} + f_k + f_{k-1} = f_k + 2 * f_{k-1}
-- statement:
--   Suspension specialization (m = 2): f_{k-1} + f_k + f_{k-1} = f_k + 2 * f_{k-1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.suspension_face_count` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L39-L42

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.suspension_face_count (fk fkm1 : Nat) :
    fkm1 + fk + fkm1 = fk + 2 * fkm1 := by sorry
