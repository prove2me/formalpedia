-- Prove2me | Theorems.hex_2e.hex_56.Thm_PeterfalviProblem_commute_two_zero_of_mem
-- name    : PeterfalviProblem.commute_two_zero_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:49.762793+00:00
-- url     : https://prove2.me/theorems/2e561e57-6203-5cef-b5e0-a605068c4ebb
-- title:
--   Peterfalvi Problem: commute two zero of mem
-- statement:
--   Conjugation by `g²` sends the layer `a` to `d` and the layer `b` to `a`. So for
--   `s ∈ commSubgroup`, `d(t)` commutes with `a(s tᵉ)` for every `t`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L88-L93
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L88-L93

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.commute_two_zero_of_mem (data : Witness p q G) (hp : p = 3) {e : ℕ}
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) (t : GaloisField p q) :
    Commute (layerFieldHom data 2 (Multiplicative.ofAdd t))
      (layerFieldHom data 0 (Multiplicative.ofAdd (s * t ^ e))) := by sorry
