-- Prove2me | Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
-- name    : PeterfalviProblem.layerFieldHom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:06.967662+00:00
-- url     : https://prove2.me/theorems/18d654de-0edd-548c-923a-e30516980f19
-- title:
--   Peterfalvi Problem: layer Field Hom apply
-- statement:
--   The Peterfalvi Problem construction uses the layer Field Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L146-L151
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L146-L151

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.layerFieldHom_apply (data : Witness p q G) (i : ℕ)
    (t : Multiplicative (GaloisField p q)) :
    layerFieldHom data i t =
      ((conjGen data) ^ i)⁻¹ * fieldHom data t * (conjGen data) ^ i := by sorry
