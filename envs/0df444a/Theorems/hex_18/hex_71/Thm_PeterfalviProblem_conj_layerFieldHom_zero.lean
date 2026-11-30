-- Prove2me | Theorems.hex_18.hex_71.Thm_PeterfalviProblem_conj_layerFieldHom_zero
-- name    : PeterfalviProblem.conj_layerFieldHom_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:39.544543+00:00
-- url     : https://prove2.me/theorems/18714621-1d76-41be-918c-a0b0e7ac04fb
-- title:
--   Peterfalvi Problem: conj layer Field Hom zero
-- statement:
--   Conjugation by `g²` sends the layer `a` to the layer `d`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L47-L51
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/CommutingSubgroup.lean#L47-L51

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.conj_layerFieldHom_zero (data : Witness p q G)
    (t : Multiplicative (GaloisField p q)) :
    (conjGen data ^ 2)⁻¹ * layerFieldHom data 0 t * conjGen data ^ 2
      = layerFieldHom data 2 t := by sorry
