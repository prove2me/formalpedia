-- Prove2me | Theorems.hex_3d.hex_ff.Thm_PeterfalviProblem_mem_commSubgroup_of_square
-- name    : PeterfalviProblem.mem_commSubgroup_of_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:34:00.664528+00:00
-- url     : https://prove2.me/theorems/3dffef67-c1e9-51de-a4db-f2962ab155b5
-- title:
--   Peterfalvi Problem: mem comm Subgroup of square
-- statement:
--   Let `c ≠ 0`. If `a(c v)` commutes with `b(s (c v)ᵉ)` for every nonzero square `v`, then
--   `s ∈ commSubgroup`. Every nonzero `t` is `c v` or `-(c v)` for such a `v`, because `-1` is not a
--   square. The sign does no harm, because `e` is odd.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L128-L172
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L128-L172

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.mem_commSubgroup_of_square (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    (hqodd : Odd q) {e : ℕ} (he : Odd e) {c s : GaloisField p q} (hc0 : c ≠ 0)
    (hkey : ∀ v : GaloisField p q, IsSquare v → v ≠ 0 →
      Commute (layerFieldHom data 0 (Multiplicative.ofAdd (c * v)))
        (layerFieldHom data 1 (Multiplicative.ofAdd (s * (c * v) ^ e)))) :
    s ∈ commSubgroup data e := by sorry
