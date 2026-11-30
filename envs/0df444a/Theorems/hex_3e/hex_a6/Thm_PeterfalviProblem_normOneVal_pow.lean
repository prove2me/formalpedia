-- Prove2me | Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
-- name    : PeterfalviProblem.normOneVal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:05.668587+00:00
-- url     : https://prove2.me/theorems/3ea6bafc-0a34-595e-b5e2-cdc18fa588e9
-- title:
--   Peterfalvi Problem: norm One Val pow
-- statement:
--   The Peterfalvi Problem construction uses the norm One Val pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L113-L115
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L113-L115

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.normOneVal_pow (u : normOneUnits p q) (k : ℕ) :
    normOneVal (u ^ k) = normOneVal u ^ k := by sorry
