-- Prove2me | Theorems.hex_30.hex_85.Thm_NRR_EMP_VariableBody_canonicalCellSet_relabel
-- name    : NRR.EMP.VariableBody.canonicalCellSet_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:21.82877+00:00
-- url     : https://prove2.me/theorems/30856e84-6aa7-567f-b833-4124254120d8
-- title:
--   Variable Body: canonical Cell Set relabel
-- statement:
--   The Variable Body construction uses the canonical Cell Set relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean#L27-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildEquivariance.lean#L27-L39

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
set_option autoImplicit true
open NRR
open Geometry
variable {n p : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.canonicalCellSet_relabel
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    EMP.VariableBody.cellSet hA C (Config.relabel σ s)
      (EMP.VariableBody.normalizedWeight hA hn C (Config.relabel σ s)) i =
    EMP.VariableBody.cellSet hA C s
      (EMP.VariableBody.normalizedWeight hA hn C s) (σ.symm i) := by sorry
